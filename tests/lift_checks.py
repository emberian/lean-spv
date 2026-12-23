"""Tests of `--check-full`, `--lift-summary` and `--run`; called by `run_tests.py`.

Alone, with `spirv-val` as a second opinion on every refused variant:

    python3 tests/lift_checks.py --spirv-val <path> [--fuzz <n>]

`--fuzz` instead compares verdicts on random operand changes: whatever `spirv-val` accepts must pass, and
what it refuses for SSA, control-flow or typing reasons must not.
"""
import argparse, concurrent.futures, json, os, pathlib, re, struct, subprocess, sys, tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import kernels

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXE = ROOT / ".lake/build/bin/leanspv-inspect"
FIXTURES = ROOT / "tests/fixtures"
OP = dict(TypeBool=20, TypeInt=21, TypeVector=23, Constant=43, Function=54, FunctionEnd=56, Load=61, Store=62,
          IAdd=128, Phi=245, LoopMerge=246, SelectionMerge=247, Label=248, Branch=249, BranchConditional=250)
# opcodes with a result type, as far as the variants below look at them
TYPED = {61, 65, 128, 130, 132, 169, 170, 171, 174, 176, 178, 194, 196, 197, 198, 199, 245}


def ask(*args):
    p = subprocess.run([EXE, *map(str, args)], capture_output=True, text=True, timeout=600)
    return p.returncode, [json.loads(l) for l in p.stdout.splitlines()]


class Module:
    """A module as a list of instructions, each a list of words."""

    def __init__(self, path):
        data = path.read_bytes()
        words = struct.unpack(f"<{len(data) // 4}I", data)
        self.header, self.insts, pos = words[:5], [], 5
        while pos < len(words):
            n = words[pos] >> 16
            self.insts.append(list(words[pos + 1:pos + n]))
            self.insts[-1].insert(0, words[pos] & 0xFFFF)
            pos += n

    def bytes(self, insts):
        words = [*self.header]
        for i in insts:
            words += [len(i) << 16 | i[0], *i[1:]]
        return struct.pack(f"<{len(words)}I", *words)

    def blocks(self):
        """(index of OpLabel, index of terminator) of every block."""
        out, start = [], None
        for n, i in enumerate(self.insts):
            if i[0] == OP["Label"]:
                start = n
            elif i[0] in (249, 250, 251, 253, 254, 255):
                out.append((start, n))
        return out


def variants(m):
    """name -> (instructions, part of the expected message)."""
    I, copy = m.insts, lambda: [list(i) for i in m.insts]
    blocks = m.blocks()
    label = {I[a][1]: (a, b) for a, b in blocks}
    find = lambda op, nth=0: [n for n, i in enumerate(I) if i[0] == OP[op]][nth]
    results = lambda a, b: [n for n in range(a, b) if I[n][0] in TYPED]
    boolean, out = I[find("TypeBool")][1], {}

    def put(name, want, *edits):
        new = copy()
        for n, k, w in edits:
            new[n][k] = w
        out[name] = (new, want)

    # an instruction and one directly after it that uses its result
    n = next(n for a, b in blocks for n in range(a + 1, b - 1)
             if I[n][0] in TYPED and I[n][0] != OP["Phi"] and I[n + 1][0] in TYPED and I[n][2] in I[n + 1][3:])
    new = copy()
    new[n], new[n + 1] = new[n + 1], new[n]
    out["use before definition"] = (new, "does not dominate it")

    # if (c) { .. x .. } y: use x in the merge block
    for a, b in blocks:
        if I[b][0] == OP["BranchConditional"] and I[b - 1][0] == OP["SelectionMerge"] and I[b][3] == I[b - 1][1]:
            arm, merge = label[I[b][2]], label[I[b][3]]
            hit = [(x, y) for x in results(*arm) for y in results(*merge)
                   if I[y][0] == OP["IAdd"] and I[x][1] == I[y][1]]
            if hit and "definition in one arm of a branch" not in out:
                x, y = hit[0]
                put("definition in one arm of a branch", "does not dominate it", (y, 3, I[x][2]))

    phi = find("Phi")
    others = [l for l in label if l not in I[phi][4::2]]
    put("OpPhi from a block that is no predecessor", "WellFormed", (phi, 4, others[0]))
    put("OpPhi naming one predecessor twice", "WellFormed", (phi, 6, I[phi][4]))
    new = copy()
    del new[phi][5:7]
    out["OpPhi without one predecessor"] = (new, "WellFormed")
    put("OpPhi of its own result at a join", "where it is not available", (phi, 3, I[phi][2]))

    sel = find("SelectionMerge")
    out["branch without a merge instruction"] = ([list(i) for n, i in enumerate(I) if n != sel], "is not structured")
    loop = find("LoopMerge")
    put("loop whose continue target is its merge block", "is not structured", (loop, 2, I[loop][1]))
    outer = next(n for n in range(len(I)) if n != sel and I[n][0] == OP["SelectionMerge"])
    put("two headers with one merge block", "is not structured", (outer, 1, I[sel][1]))

    flag = next(n for a, b in blocks for n in results(a, b) if I[n][1] == boolean and
                any(I[k][0] == OP["IAdd"] for k in range(n, b)))
    add = next(k for k in range(flag, len(I)) if I[k][0] == OP["IAdd"])
    put("addition of a Boolean", "integer operation on bool", (add, 3, I[flag][2]))
    cond = next(b for a, b in blocks if I[b][0] == OP["BranchConditional"] and
                any(I[k][1] != boolean and I[k][0] == OP["Load"] for k in results(a, b)))
    a = max(a for a, b in blocks if b == cond)
    number = next(k for k in results(a, cond) if I[k][1] != boolean and I[k][0] == OP["Load"])
    put("branch on an integer", "condition of type", (cond, 1, I[number][2]))
    load = find("Load")
    put("load at another type", "load of", (load, 1, boolean))
    vec = find("TypeVector")
    base = next(n for n, i in enumerate(I) if i[0] == OP["TypeInt"] and i[1] == I[vec][2])
    new = copy()
    new.insert(base, new.pop(vec))
    out["type used before its declaration"] = (new, "before its definition")
    return out


def full_check(check):
    names = sorted(p for p in FIXTURES.glob("*.spv") if json.loads((FIXTURES / "expected.json").read_text())[p.name]["valid"])
    with concurrent.futures.ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        for path, (_, (row,)) in zip(names, pool.map(lambda p: ask("--json", "--check-full", "--lift-summary", p), names)):
            check(row["ok"] and "error" not in row and "kernel" in row,
                  f"{path.name}: full check: {row.get('error')} {row.get('liftError')}")
            if path.name.startswith("emb_reedsol"):
                k = row["kernel"]
                got = [(b["kind"], b["binding"]) for b in k["buffers"] if b["kind"] in ("storage", "push constant")]
                check(k["localSize"] == [32, 4, 1] and sorted(got) ==
                      [("push constant", 0), *(("storage", i) for i in range(4))], f"{path.name}: {k}")
    return len(names)


def refused(check, spirv_val=None):
    m = Module(FIXTURES / "emb_reedsol_turbine.spv")
    cases = variants(m)
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for n, (name, (insts, _)) in enumerate(cases.items()):
            paths.append(pathlib.Path(tmp) / f"{n}.spv")
            paths[-1].write_bytes(m.bytes(insts))
        _, plain = ask("--json", *paths)
        code, rows = ask("--json", "--check-full", *paths)
        check(code == 1, f"refused variants: exit status {code}")
        for (name, (_, want)), path, before, row in zip(cases.items(), paths, plain, rows):
            check(before["ok"], f"{name}: refused before the full check: {before.get('error')}")
            check(not row["ok"] and want in row.get("error", ""), f"{name}: wanted '{want}', got {row.get('error')}")
            if spirv_val:
                p = subprocess.run([spirv_val, "--target-env", "vulkan1.3", path], capture_output=True, text=True)
                print(f"{name}\n    ours       {row.get('error')}\n    spirv-val  {p.stderr.splitlines()[:1]}")
                check(p.returncode != 0, f"{name}: spirv-val accepts it")
    return len(cases)


# Lean file, namespace of its `words`, fixture
PROVED = [("Vulkan/AllReduceBinary", "AllReduce", "all_reduce"),
          ("Verify/SubgroupReduceBinary", "SubgroupReduce", "subgroup_reduce"),
          ("Verify/LtHashReduceBinary", "LtHashReduce", "lthash_reduce"),
          ("Verify/FissionScanBinary", "FissionScan", "fission_scan"),
          ("Verify/Gf2_64ClmulBinary", "Gf2_64Clmul", "gf2_64_butterfly"),
          ("Verify/Blake3CompressBinary", "Blake3Compress", "blake3_compress"),
          ("Verify/LtHashShader", "LtHashShader", "emb_blake3_lthash"),
          ("Verify/KeccakGkrLut192Binary", "KeccakGkrLut192", "dsig_keccak_gkr_lut_192"),
          ("Verify/KeccakGkrLut320Binary", "KeccakGkrLut320", "dsig_keccak_gkr_lut"),
          ("Verify/KeccakGkrReduceBinary", "KeccakGkrReduce", "dsig_keccak_gkr_reduce"),
          ("Verify/BinPcsSumcheckShader", "BinPcsSumcheckShader", "dsig_binpcs_sumcheck_192"),
          ("Verify/KeccakGkrGridShader", "KeccakGkrGridShader", "dsig_keccak_gkr_grid_192"),
          ("Verify/BinPcsMobiusShader", "BinPcsMobiusShader", "dsig_binpcs_mobius_192"),
          ("Verify/BinMerkleLeafShader", "BinMerkleLeafShader", "dsig_bin_merkle_leaf_keccak"),
          ("Verify/BinMerkleNodeShader", "BinMerkleNodeShader", "dsig_bin_merkle_node_keccak"),
          ("Verify/FissionNoBarrierBinary", "FissionNoBarrier", "fission_no_barrier"),
          ("Verify/FissionBufferBarrierBinary", "FissionBufferBarrier", "fission_buffer_barrier"),
          ("Verify/WrongBinaries", "MissingBarrier", "missing_barrier"),
          ("Verify/WrongBinaries", "DivergentBarrier", "divergent_barrier"),
          ("Verify/WrongBinaries", "InactiveShuffle", "inactive_shuffle")]


def proved_binaries(check):
    """The words embedded in the proofs are the fixtures."""
    for module, namespace, name in PROVED:
        text = (ROOT / f"LeanSpv/{module}.lean").read_text()
        text = text[re.search(rf"^namespace .*\b{namespace}$", text, re.M).end():]
        words = text[text.index("def words"):]
        words = words[:words.index("]")]
        if "ofLines" in words:  # lines of 14 hexadecimal words, the last one padded
            count = int(re.search(r"ofLines (\d+)", words)[1])
            words = [int(l[i:i + 8], 16) for l in re.findall(r"0x([0-9a-f]+)", words) for i in range(0, len(l), 8)][:count]
        else:
            words = [int(w) for w in words[words.index("#[") + 2:].replace(",", " ").split()]
        data = (FIXTURES / f"{name}.spv").read_bytes()
        check(struct.pack(f"<{len(words)}I", *words) == data, f"{module}.lean and {name}.spv differ")


def runs(check):
    """Execute the lifted kernels and compare every final buffer."""
    with tempfile.TemporaryDirectory() as tmp:
        def one(item):
            n, (name, (module, make)) = item
            job, want = make()
            path = pathlib.Path(tmp) / f"{n}.json"
            path.write_text(json.dumps(job))
            code, (got,) = ask("--run", FIXTURES / f"{module}.spv", path)
            return name, code == 0 and all(got["buffers"][k] == v for k, v in want.items()), got
        with concurrent.futures.ThreadPoolExecutor(min(5, os.cpu_count() or 1)) as pool:
            for name, ok, got in pool.map(one, enumerate(kernels.KERNELS.items())):
                check(ok, f"{name}: {got.get('error', 'wrong bytes')}")
        # reads past a buffer are reported, not defaulted
        job, _ = kernels.reedsol(4, 4, 8)
        job["buffers"]["2"] = job["buffers"]["2"][:32]
        path = pathlib.Path(tmp) / "short.json"
        path.write_text(json.dumps(job))
        code, (got,) = ask("--run", FIXTURES / "emb_reedsol_turbine.spv", path)
        check(code == 1 and "outOfBoundsAccess" in got.get("error", ""), f"short buffer: {got}")
    return len(kernels.KERNELS) + 1


def fuzz(spirv_val, count, seed):
    import collections, random
    rng, module = random.Random(seed), Module(FIXTURES / "emb_reedsol_turbine.spv")
    start = next(n for n, i in enumerate(module.insts) if i[0] == OP["Function"])
    ids = sorted({w for i in module.insts[start:] for w in i[1:] if 0 < w < module.header[3]})
    sites = [(n, k) for n in range(start, len(module.insts)) for k in range(1, len(module.insts[n]))
             if module.insts[n][0] not in (43, 54, 56, 248)]

    def one(n, tmp):
        insts = [list(i) for i in module.insts]
        where, k = sites[n[0]]
        # half of the time an id used nearby, which is more often well-typed
        near = [w for i in module.insts[max(start, where - 12):where + 12] for w in i[1:] if w in id_set]
        insts[where][k] = near[n[1] % len(near)] if n[2] and near else ids[n[1] % len(ids)]
        if insts == module.insts:
            return None
        path = pathlib.Path(tmp) / f"{n[3]}.spv"
        path.write_bytes(module.bytes(insts))
        _, (row,) = ask("--json", "--check-full", path)
        p = subprocess.run([spirv_val, "--target-env", "vulkan1.3", path], capture_output=True, text=True)
        path.unlink()
        return row["ok"], p.returncode == 0, row.get("error"), "".join(p.stderr.splitlines()[:1]), module.insts[where], insts[where]

    id_set, tally, odd = set(ids), collections.Counter(), []
    plan = [(rng.randrange(len(sites)), rng.randrange(10**9), rng.random() < 0.7, n) for n in range(count)]
    with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(8) as pool:
        for r in pool.map(lambda n: one(n, tmp), plan):
            if r:
                tally[r[:2]] += 1
                if r[0] != r[1]:
                    odd.append(r)
    for r in odd:
        print("ours", "accepts" if r[0] else "refuses", "| ours:", r[2], "| spirv-val:", r[3], "|", r[4], "->", r[5])
    print({f"ours {a}, spirv-val {b}": n for (a, b), n in sorted(tally.items())})


def run_all(check, spirv_val=None):
    proved_binaries(check)
    return (f"{full_check(check)} modules fully checked and lifted, {refused(check, spirv_val)} invalid variants, "
            f"{runs(check)} kernel runs")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--spirv-val")
    ap.add_argument("--fuzz", type=int)
    ap.add_argument("--seed", type=int, default=1)
    args, failures = ap.parse_args(), []
    if args.fuzz:
        sys.exit(fuzz(args.spirv_val, args.fuzz, args.seed))
    summary = run_all(lambda ok, what: ok or failures.append(what), args.spirv_val)
    for f in failures:
        print("FAIL", f[:600], file=sys.stderr)
    print(summary, "FAILED" if failures else "ok")
    sys.exit(bool(failures))
