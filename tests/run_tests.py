#!/usr/bin/env python3
"""End-to-end tests of `leanspv-inspect`.

    lake build leanspv-inspect && python3 tests/run_tests.py [--shaders DIR]

* every fixture, and every module in DIR, against the SPIRV-Tools summary in its `expected.json`
  (made by `tests/spirv_oracle.py`);
* the grammar tables compiled into the binary against the Khronos JSON;
* small modules in `tests/cases`, each about one rule, against the verdicts of `spirv-val` recorded by
  `tests/make_cases.py`, in the universal and in the Vulkan environment;
* `tests/complete`: the rules that only `--vulkan-full` checks (`tests/complete_cases.py`);
* `tests/lifted`: what the lifter makes of single instructions (`tests/lifted_cases.py`);
* malformed variants of a fixture, each of which must be refused for the right reason;
* the full check, the lifter and its kernel runs (`tests/lift_checks.py`).
"""
import argparse, json, pathlib, re, struct, subprocess, sys, tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import complete_cases
import lift_checks
import lifted_cases

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXE = ROOT / ".lake/build/bin/leanspv-inspect"
FIXTURES = ROOT / "tests/fixtures"
failures, checks = [], 0


def check(cond, what):
    global checks
    checks += 1
    if not cond:
        failures.append(what)


def run(*args, stdin=None):
    p = subprocess.run([EXE, *map(str, args)], capture_output=True, text=True, input=stdin, timeout=60)
    return p.returncode, p.stdout


def inspect(paths, *flags):
    code, out = run("--json", *flags, *paths)
    rows = [json.loads(l) for l in out.splitlines()]
    assert len(rows) == len(paths), f"{len(rows)} reports for {len(paths)} files"
    return code, rows


def against_reference(directory):
    expected = json.loads((directory / "expected.json").read_text())
    check(sorted(expected) == sorted(p.name for p in directory.glob("*.spv")), f"{directory}: expected.json names other files")
    names = sorted(expected)
    _, rows = inspect([directory / n for n in names])
    for name, got in zip(names, rows):
        want = expected[name]
        check(got["ok"] == want["valid"], f"{name}: ok={got['ok']} ({got.get('error')}), reference: {want['valid']}")
        check(got.get("roundTrip") is True, f"{name}: round trip")
        keys = ["bytes", "version", "bound", "instructions", "opcodes"]
        if got["ok"]:
            keys += ["capabilities", "entryPoints", "definedIds", "functions"]
        for k in keys:
            check(got[k] == want[k], f"{name}: {k}: {got[k]} but reference {want[k]}")
    _, rows = inspect([directory / n for n in names], "--vulkan")
    for name, got in zip(names, rows):
        check(got["ok"] == expected[name]["valid"], f"{name} --vulkan: ok={got['ok']} ({got.get('error')})")
    _, rows = inspect([directory / n for n in names], "--vulkan-full")
    for name, got in zip(names, rows):
        check(got["ok"] == expected[name]["valid"], f"{name} --vulkan-full: ok={got['ok']} ({got.get('error')})")
    return len(names)


def teeth_words():
    """The words in `Binary/ValidateTeeth.lean` are the files it names."""
    text = (ROOT / "LeanSpv/Binary/ValidateTeeth.lean").read_text()
    found = re.findall(r"/-- `tests/complete/([\w-]+)\.spv`.*?#\[(.*?)\]", text, re.S)
    check(len(found) == 9, f"ValidateTeeth.lean: {len(found)} binaries")
    for name, words in found:
        words = [int(w) for w in words.replace(",", " ").split()]
        check(struct.pack(f"<{len(words)}I", *words) == (ROOT / f"tests/complete/{name}.spv").read_bytes(), f"ValidateTeeth.lean and {name}.spv differ")


def rule_cases():
    directory = ROOT / "tests/cases"
    expected = json.loads((directory / "expected.json").read_text())
    names = sorted(expected)
    check(names == sorted(p.stem for p in directory.glob("*.spv")), "tests/cases: expected.json names other files")
    for flags, key in [((), "universal"), (("--vulkan",), "vulkan")]:
        _, rows = inspect([directory / f"{n}.spv" for n in names], *flags)
        for n, got in zip(names, rows):
            want = expected[n]
            # `stricter` marks a Vulkan rule of ours that the recorded spirv-val does not check.
            ok = want[key]["ok"] and not (key == "vulkan" and want["stricter"])
            check(got["ok"] == ok, f"case {n} ({key}): {got.get('error')}; spirv-val: {want[key]}")
            check(ok or want["error"] in got.get("error", ""), f"case {n} ({key}): wanted '{want['error']}', got {got.get('error')}")
            check(got["roundTrip"], f"case {n}: round trip")
    return len(names)


def grammar():
    core = json.loads((ROOT / "vendor/khronos/spirv.core.grammar.json").read_text())
    glsl = json.loads((ROOT / "vendor/khronos/extinst.glsl.std.450.grammar.json").read_text())
    got = json.loads(run("--dump-grammar")[1])
    squash = lambda s: " ".join(s.split())
    specs = lambda ps: [[p["kind"], p.get("quantifier", ""), squash(p.get("name", ""))] for p in ps]
    caps = next(k for k in core["operand_kinds"] if k["kind"] == "Capability")["enumerants"]
    canon = {n: c["enumerant"] for c in caps for n in [c["enumerant"], *c.get("aliases", [])]}

    def compare(ours, theirs, what):
        check(len(ours) == len(theirs), f"{what}: {len(ours)} instructions, JSON has {len(theirs)}")
        ours = {i["opcode"]: i for i in ours}
        for i in theirs:
            o, ops = ours.get(i["opcode"]), specs(i.get("operands", []))
            if o is None:
                check(False, f"{what}: {i['opname']} missing")
                continue
            kinds = [k for k, _, _ in ops]
            check(o["name"] == i["opname"] and o["operands"] == ops, f"{what}: {i['opname']}: {o}")
            if what == "core":
                check(o["aliases"] == i.get("aliases", []) and o["extensions"] == i.get("extensions", [])
                      and o["capabilities"] == list(dict.fromkeys(canon[c] for c in i.get("capabilities", [])))
                      and (o["version"] or "None") == i.get("version", "None")
                      and o["resultType"] == ("IdResultType" in kinds) and o["resultId"] == ("IdResult" in kinds)
                      and o["class"].split(".")[-1].strip("«»") == i["class"], f"{what}: {i['opname']}: {o}")

    compare(got["instructions"], core["instructions"], "core")
    compare(got["glsl"], glsl["instructions"], "glsl")

    direct = {c["enumerant"]: [canon[d] for d in c.get("capabilities", [])] for c in caps}
    for c in direct:
        reached, todo = set(), [c]
        while todo:
            d = todo.pop()
            if d not in reached:
                reached.add(d)
                todo += direct[d]
        check(set(got["capabilityClosure"].get(c, [])) == reached, f"closure of {c}")

    queries, answers = [], []
    for k in core["operand_kinds"]:
        if "enumerants" not in k:
            continue
        num = lambda e: e["value"] if isinstance(e["value"], int) else int(e["value"], 0)
        values = {num(e): (specs(e.get("parameters", [])),
                           [list(dict.fromkeys(canon[c] for c in e.get("capabilities", [])))]) for e in k["enumerants"]}
        bits = sorted(v for v in values if v)
        if k["category"] == "BitEnum":
            values = {v: (p, [c for c in cs if c and v]) for v, (p, cs) in values.items()}
            values[0] = ([], [])
            values[sum(bits)] = tuple([x for b in bits for x in values[b][n]] for n in (0, 1))
            undeclared = [1 << b for b in range(32) if 1 << b not in bits]
        else:
            undeclared = [w for v in bits + [0] for w in (v + 1, v - 1) if w >= 0 and w not in values]
        for v, want in [*values.items(), *((u, None) for u in undeclared)]:
            queries.append(f"{k['kind']} {v}")
            answers.append(want)
    out = [json.loads(l) for l in run("--enum-queries", stdin="\n".join(queries) + "\n")[1].splitlines()]
    check(len(out) == len(queries), "enum queries: wrong number of answers")
    for q, a, want in zip(queries, out, answers):
        want = want and dict(params=want[0], capabilities=want[1])
        check(a == want, f"enumerant {q}: {a} but JSON gives {want}")


def malformed():
    data = (FIXTURES / "tr_naive.spv").read_bytes()
    words = list(struct.unpack(f"<{len(data) // 4}I", data))
    insts, pos = [], 5  # (offset, opcode, word count)
    while pos < len(words):
        insts.append((pos, words[pos] & 0xFFFF, words[pos] >> 16))
        pos += words[pos] >> 16
    OP = dict(ExtInstImport=11, MemoryModel=14, EntryPoint=15, Capability=17, TypeInt=21, Constant=43, Function=54,
              FunctionEnd=56, Variable=59, Load=61, Decorate=71, Label=248, Branch=249, SelectionMerge=247,
              BranchConditional=250, Phi=245, ReturnValue=254)
    find = lambda op, nth=0: [i for i in insts if i[1] == OP[op]][nth]

    def at(*edits):
        w = list(words)
        for offset, value in edits:
            w[offset] = value
        return w

    def splice(offset, count, new=()):
        return words[:offset] + list(new) + words[offset + count:]

    bound = words[3]
    label, label2 = find("Label"), find("Label", 1)
    branch, sel, cond = find("Branch"), find("SelectionMerge"), find("BranchConditional")
    load, cap, mm, dec = find("Load"), find("Capability"), find("MemoryModel"), find("Decorate")
    fn_end, const, ty, entry = find("FunctionEnd"), find("Constant"), find("TypeInt"), find("EntryPoint")
    local = next(i for i in insts if i[1] == OP["Variable"] and i[0] > label[0])
    last = insts[-1][0]
    text = lambda i: words[i[0]:i[0] + i[2]]
    cases = [
        ("bad magic", at((0, 0x07230204)), "not the SPIR-V magic number"),
        ("short header", words[:4], "header needs 5"),
        ("empty", [], "header needs 5"),
        ("zero bound", at((3, 0)), "id bound is 0"),
        ("schema", at((4, 1)), "schema word is 1"),
        ("version 1.7", at((1, 0x00010700)), "is not a SPIR-V version"),
        ("version low byte", at((1, words[1] | 1)), "is not a SPIR-V version"),
        ("zero word count", at((load[0], OP["Load"])), f"instruction at word {load[0]} has word count 0"),
        ("truncated last instruction", at((last, 2 << 16 | OP["FunctionEnd"])), f"instruction at word {last} claims 2 words, but 1 remain"),
        ("cut inside an instruction", words[:load[0] + 2], f"claims {load[2]} words, but 2 remain"),
        ("unknown opcode", at((load[0], load[2] << 16 | 0xFFFE)), "opcode 65534 is not in the grammar"),
        ("missing operand", splice(label[0], 2, [1 << 16 | OP["Label"]]), "OpLabel: missing operand of kind IdResult"),
        ("extra operand", splice(label[0], 2, [3 << 16 | OP["Label"], words[label[0] + 1], 7]), "OpLabel: 1 words left over"),
        ("undeclared capability", at((cap[0] + 1, 99999)), "OpCapability: 99999 is not a declared Capability"),
        ("constant of non-numeric type", at((const[0] + 1, bound - 1)), "OpConstant: literal width depends"),
        ("id over bound", at((load[0] + 3, bound)), f"OpLoad uses id {bound}, outside 1..{bound - 1}"),
        ("id zero", at((load[0] + 3, 0)), "OpLoad uses id 0"),
        ("duplicate id", at((label2[0] + 1, words[label[0] + 1])), "is defined twice"),
        ("undefined id", at((3, bound + 1), (load[0] + 3, bound)), f"OpLoad uses id {bound}, which nothing defines"),
        ("no memory model", splice(mm[0], mm[2]), "expected OpMemoryModel"),
        ("header only", words[:5], "OpMemoryModel is missing"),
        ("capability after memory model", splice(mm[0], mm[2], text(mm) + text(cap)), "OpCapability is out of place"),
        ("decoration among types", splice(ty[0], ty[2], text(ty) + text(dec)), "OpDecorate is out of place"),
        ("type inside a block", splice(label[0], 2, text(label) + [3 << 16 | 22, bound - 1, 32]), "OpTypeFloat is out of place"),
        ("missing function end", splice(last, 1), "module ends early"),
        ("function end inside a block", splice(branch[0], 2, [1 << 16 | OP["FunctionEnd"]]), "OpFunctionEnd is out of place: expected a block terminator"),
        ("branch to a non-label", at((branch[0] + 1, words[ty[0] + 1])), "is not a block of the function"),
        ("merge to a non-label", at((sel[0] + 1, words[ty[0] + 1])), "is not a block of the function"),
        ("merge not last", splice(cond[0], 0, text(sel)), "merge instruction not directly before the terminator"),
        ("loop merge before a return", splice(cond[0], cond[2], [1 << 16 | 253]), "OpSelectionMerge cannot precede OpReturn"),
        ("global function-storage variable", at((find("Variable")[0] + 3, 7)), "has storage class Function"),
        ("local non-function-storage variable", at((local[0] + 3, 6)), "not of storage class Function"),
        ("entry point that is no function", at((entry[0] + 2, words[ty[0] + 1])), "is not a function"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        tmp, paths = pathlib.Path(tmp), []
        for n, (_, w, _) in enumerate(cases):
            paths.append(tmp / f"{n}.spv")
            paths[-1].write_bytes(struct.pack(f"<{len(w)}I", *w))
        code, rows = inspect(paths)
        check(code == 1, f"malformed files: exit status {code}")
        for (what, _, want), got in zip(cases, rows):
            check(not got["ok"] and want in got.get("error", ""), f"{what}: wanted '{want}', got {got.get('error')}")

        (tmp / "odd.spv").write_bytes(data + b"\0")
        (tmp / "big.spv").write_bytes(struct.pack(f">{len(words)}I", *words))
        _, (odd, big, little) = inspect([tmp / "odd.spv", tmp / "big.spv", FIXTURES / "tr_naive.spv"])
        check("not a multiple of 4" in odd.get("error", ""), f"odd size: {odd}")
        check(big["ok"] and big["byteOrder"] == "big", f"big-endian file: {big}")
        same = lambda r: {k: v for k, v in r.items() if k not in ("file", "byteOrder")}
        check(same(big) == same(little), "byte orders give different reports")
        check(run(tmp / "absent.spv")[0] == 1, "missing file: exit status")
    return len(cases) + 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--shaders", type=pathlib.Path, help="more modules, with their own expected.json")
    args = ap.parse_args()
    n = against_reference(FIXTURES)
    if args.shaders:
        n += against_reference(args.shaders)
    cases = rule_cases()
    complete = complete_cases.run(check, EXE)
    lifted = lifted_cases.run(check, EXE)
    teeth_words()
    grammar()
    bad = malformed()
    print(lift_checks.run_all(check))
    emit = subprocess.run([sys.executable, ROOT / "tests/test_emit_sbpf.py"], capture_output=True, text=True)
    print((emit.stdout.strip().splitlines() or ["test_emit_sbpf: no output"])[-1])
    check(emit.returncode == 0, f"test_emit_sbpf: {emit.stderr}")
    for f in failures:
        print("FAIL", f[:600], file=sys.stderr)
    print(f"{n} modules against SPIRV-Tools, {cases} rule cases, {complete} complete-validator cases, {lifted} lifter cases, {bad} malformed variants, grammar tables: "
          f"{checks - len(failures)}/{checks} checks pass")
    sys.exit(bool(failures))
