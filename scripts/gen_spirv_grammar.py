#!/usr/bin/env python3
"""Generate `LeanSpv/Grammar/Generated.lean` and `LeanSpv/Grammar/Generated/*.lean` from the vendored Khronos grammar JSON.

    python3 scripts/gen_spirv_grammar.py            # rewrite the generated files
    python3 scripts/gen_spirv_grammar.py --check    # exit 1 if a committed file is stale

Output depends only on the two JSON files, so it is byte-for-byte reproducible.

Where the JSON carries several names for one numeric value (as an `aliases` field, or as repeated
entries), the first name is canonical and becomes the constructor; the others stay reachable through
`aliases` and `ofName?`.
"""
import argparse, json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORE = ROOT / "vendor/khronos/spirv.core.grammar.json"
GLSL = ROOT / "vendor/khronos/extinst.glsl.std.450.grammar.json"
OUT = ROOT / "LeanSpv/Grammar/Generated.lean"  # umbrella; the parts are in LeanSpv/Grammar/Generated/

# Operand kinds whose Lean type is hand-written in `LeanSpv.Core.Types`. They get an enumerant table
# here but no second inductive; `LeanSpv.Grammar.CoreAgreement` ties the shared types to the tables.
CORE_KINDS = {"StorageClass", "Scope", "GroupOperation", "MemorySemantics"}

QUANT = {None: "one", "?": "optional", "*": "many"}


def ident(s):
    return s if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", s) else f"«{s}»"


def lstr(s):
    return json.dumps(re.sub(r"\s+", " ", s).strip(), ensure_ascii=False)


def llist(xs):
    return "[" + ", ".join(xs) + "]"


def number(v):
    return v if isinstance(v, int) else int(v, 0)


def canonicalize(entries, name_key, value_key):
    """Merge entries sharing a value; result is sorted by value."""
    by_value, names = {}, {}
    for e in entries:
        v, n = number(e[value_key]), e[name_key]
        if v in by_value:
            by_value[v]["aliases"].append(n)
        else:
            by_value[v] = dict(e, value=v, name=n, aliases=[])
        by_value[v]["aliases"] += e.get("aliases", [])
        for a in [n, *e.get("aliases", [])]:
            if names.setdefault(a, v) != v:
                sys.exit(f"name {a} denotes both {names[a]} and {v}")
    out = [by_value[v] for v in sorted(by_value)]
    for e in out:
        e["aliases"] = list(dict.fromkeys(a for a in e["aliases"] if a != e["name"]))
    return out


def spec(o):
    return f"⟨.{ident(o['kind'])}, .{QUANT[o.get('quantifier')]}, {lstr(o.get('name', ''))}⟩"


class Emitter:
    def __init__(self):
        self.lines = []

    def __call__(self, s=""):
        self.lines.append(s)

    def partial_match(self, sig, rows, default, total):
        """`rows` are the (constructor, value) pairs that differ from `default`, out of `total`."""
        if not rows:
            self(f"{sig} := fun _ => {default}")
            return
        self(sig)
        for c, v in rows:
            self(f"  | .{ident(c)} => {v}")
        if len(rows) < total:
            self(f"  | _ => {default}")

    def search_tree(self, entries, lo, hi, indent):
        pad = "  " * indent
        if hi - lo == 1:
            self(f"{pad}.{ident(entries[lo]['name'])}")
            return
        mid = (lo + hi) // 2
        self(f"{pad}if w < {entries[mid]['value']} then")
        self.search_tree(entries, lo, mid, indent + 1)
        self(f"{pad}else")
        self.search_tree(entries, mid, hi, indent + 1)

    def enum(self, ty, entries, word, doc):
        """Inductive + name/aliases/toWord/ofWord? + both round-trip laws."""
        self(f"/-- {doc} -/")
        self(f"inductive {ty} where")
        for e in entries:
            self(f"  | {ident(e['name'])}")
        self("  deriving DecidableEq, Inhabited")
        self()
        self(f"namespace {ty}")
        self()
        self("/-- Canonical Khronos name. -/")
        self(f"def name : {ty} → String")
        for e in entries:
            self(f"  | .{ident(e['name'])} => {lstr(e['name'])}")
        self()
        self(f"instance : ToString {ty} := ⟨name⟩")
        self(f"instance : Repr {ty} := ⟨fun x _ => x.name⟩")
        self()
        self("/-- Other official names of the same numeric value. -/")
        self.partial_match(f"def aliases : {ty} → List String",
                           [(e["name"], llist(map(lstr, e["aliases"]))) for e in entries if e["aliases"]], "[]", len(entries))
        self()
        self(f"def all : List {ty} := [")
        for i, e in enumerate(entries):
            self(f"  .{ident(e['name'])}" + ("," if i + 1 < len(entries) else "]"))
        self()
        self("/-- Look up a canonical name or an alias. -/")
        self(f"def ofName? (s : String) : Option {ty} := all.find? fun x => x.name == s || x.aliases.contains s")
        self()
        self(f"def toWord : {ty} → {word}")
        for e in entries:
            self(f"  | .{ident(e['name'])} => {e['value']}")
        self()
        self("/-- Binary search for the only constructor that can carry `w`. -/")
        self(f"def candidate (w : {word}) : {ty} :=")
        self.search_tree(entries, 0, len(entries), 1)
        self()
        self(f"def ofWord? (w : {word}) : Option {ty} :=")
        self("  if (candidate w).toWord = w then some (candidate w) else none")
        self()
        self(f"theorem candidate_toWord (x : {ty}) : candidate x.toWord = x := by cases x <;> rfl")
        self()
        self(f"@[simp] theorem ofWord?_toWord (x : {ty}) : ofWord? x.toWord = some x := by")
        self("  simp [ofWord?, candidate_toWord]")
        self()
        self(f"theorem toWord_of_ofWord? {{w : {word}}} {{x : {ty}}} (h : ofWord? w = some x) : x.toWord = w := by")
        self("  unfold ofWord? at h; split at h <;> simp_all")
        self()
        self(f"theorem toWord_injective {{x y : {ty}}} (h : x.toWord = y.toWord) : x = y := by")
        self("  rw [← candidate_toWord x, h, candidate_toWord]")
        self()
        self(f"end {ty}")
        self()

    def mask(self, kind, bits):
        """Bit set whose carrier is exactly the words made of declared bits."""
        ty, bit = f"{kind}Mask", f"{kind}Bit"
        known = 0
        for b in bits:
            known |= b["value"]
        self(f"/-- A `{kind}` mask: a word with no bits outside the declared enumerants. -/")
        self(f"structure {ty} where")
        self("  bits : UInt32")
        self(f"  known : bits &&& ~~~{known:#x} = 0")
        self("  deriving DecidableEq")
        self()
        self(f"namespace {ty}")
        self()
        self(f"/-- Union of all declared `{bit}` values. -/")
        self(f"def knownBits : UInt32 := {known:#x}")
        self(f"def none : {ty} := ⟨0, by decide⟩")
        self(f"instance : Inhabited {ty} := ⟨none⟩")
        self(f"def toWord (m : {ty}) : UInt32 := m.bits")
        self(f"def ofWord? (w : UInt32) : Option {ty} :=")
        self(f"  if h : w &&& ~~~{known:#x} = 0 then some ⟨w, h⟩ else Option.none")
        self(f"def has (m : {ty}) (b : {bit}) : Bool := m.bits &&& b.toWord != 0")
        self("/-- Set bits, lowest first (the order in which their parameters follow the mask word). -/")
        self(f"def toList (m : {ty}) : List {bit} := {bit}.all.filter m.has")
        self(f"instance : Repr {ty} := ⟨fun m _ => repr m.toList⟩")
        self()
        self(f"@[simp] theorem ofWord?_toWord (m : {ty}) : ofWord? m.toWord = some m := by")
        self("  exact dite_eq_left m.known")
        self()
        self(f"theorem toWord_of_ofWord? {{w : UInt32}} {{m : {ty}}} (h : ofWord? w = some m) : m.toWord = w := by")
        self("  unfold ofWord? at h; split at h <;> simp at h; subst h; rfl")
        self()
        self(f"end {ty}")
        self()


DOC = """\
/-!
# {title}

GENERATED by `scripts/gen_spirv_grammar.py` from `vendor/khronos/spirv.core.grammar.json` and
`vendor/khronos/extinst.glsl.std.450.grammar.json`. Do not edit; rerun the script.
{body}-/
"""

UMBRELLA_BODY = """
Every value enumeration `T` comes with `T.toWord`, `T.ofWord?` and the two laws
`T.ofWord?_toWord` and `T.toWord_of_ofWord?`. Every bit enumeration `K` comes with the flags `KBit`
and the mask type `KMask`, under the same laws. `StorageClass`, `Scope`, `GroupOperation` and
`MemorySemantics` have their types in `LeanSpv.Core.Types` and appear here as enumerant tables.

The parts are separate modules so that they build in parallel.
"""


class Part(Emitter):
    """One generated module."""

    def __init__(self, name, title, imports):
        super().__init__()
        self.name, self.gates = name, []
        for i in imports:
            self(f"import {i}")
        self()
        self(DOC.format(title=title, body=""))
        self("set_option maxRecDepth 100000")
        self("set_option maxHeartbeats 4000000")
        self()
        self("namespace LeanSpv.Grammar")
        self()

    def enum(self, ty, *rest):
        super().enum(ty, *rest)
        self.gates.append(ty)

    def mask(self, kind, bits):
        super().mask(kind, bits)
        self.gates.append(kind + "Mask")

    def finish(self):
        for t in self.gates:
            self(f"#leanspv_verify_axioms {t}.ofWord?_toWord")
            self(f"#leanspv_verify_axioms {t}.toWord_of_ofWord?")
        self()
        self("end LeanSpv.Grammar")
        return "\n".join(self.lines) + "\n"


def generate():
    core, glsl = json.loads(CORE.read_text()), json.loads(GLSL.read_text())
    gen = "LeanSpv.Grammar.Generated"
    spec_name = f"SPIR-V {core['major_version']}.{core['minor_version']} (revision {core['revision']})"
    e = base = Part("Base", f"{spec_name}: operand kinds and capabilities", ["LeanSpv.Core.AxiomGate"])
    e(f"def specMajor : Nat := {core['major_version']}")
    e(f"def specMinor : Nat := {core['minor_version']}")
    e(f"def specRevision : Nat := {core['revision']}")
    e()

    kinds = core["operand_kinds"]
    enums = {k["kind"]: canonicalize(k["enumerants"], "enumerant", "value") for k in kinds if "enumerants" in k}
    category = {k["kind"]: k["category"] for k in kinds}
    for k, c in category.items():
        if c == "BitEnum":
            for b in enums[k]:
                if b["value"] and b["value"] & (b["value"] - 1):
                    sys.exit(f"{k}.{b['name']} is not a single bit")
                if not b["value"] and b.get("parameters"):
                    sys.exit(f"{k}.{b['name']} is zero but has parameters")

    e("inductive OperandCategory where")
    for c in dict.fromkeys(category.values()):
        e(f"  | {ident(c)}")
    e("  deriving DecidableEq, Repr, Inhabited")
    e()
    e("/-- Every operand kind of the grammar. -/")
    e("inductive OperandKind where")
    for k in kinds:
        e(f"  | {ident(k['kind'])}")
    e("  deriving DecidableEq, Inhabited")
    e()
    e("namespace OperandKind")
    e()
    e("def name : OperandKind → String")
    for k in kinds:
        e(f"  | .{ident(k['kind'])} => {lstr(k['kind'])}")
    e()
    e("instance : ToString OperandKind := ⟨name⟩")
    e("instance : Repr OperandKind := ⟨fun x _ => x.name⟩")
    e()
    e("def category : OperandKind → OperandCategory")
    for k in kinds:
        e(f"  | .{ident(k['kind'])} => .{ident(k['category'])}")
    e()
    e("/-- Components of a composite kind, in order; empty for the others. -/")
    e.partial_match("def bases : OperandKind → List OperandKind",
                    [(k["kind"], llist("." + ident(b) for b in k["bases"])) for k in kinds if "bases" in k], "[]", len(kinds))
    e()
    e("end OperandKind")
    e()
    e("""/-- How often an operand occurs: once, at most once (`?`), any number of times (`*`). -/
inductive Quantifier where
  | one
  | optional
  | many
  deriving DecidableEq, Repr, Inhabited

/-- One operand position of an instruction, or one parameter of an enumerant. -/
structure OperandSpec where
  kind  : OperandKind
  quant : Quantifier := .one
  name  : String := ""
  deriving DecidableEq, Repr, Inhabited

""")

    cap_name = {n: c["name"] for c in enums["Capability"] for n in [c["name"], *c["aliases"]]}

    def caps(x):
        return llist("." + ident(c) for c in dict.fromkeys(cap_name[c] for c in x.get("capabilities", [])))

    def params(rows):
        return [(r["name"], llist(map(spec, r["parameters"]))) for r in rows if r.get("parameters")]

    order = ["Capability"] + [k for k in enums if k != "Capability"]
    # Split the remaining enumerations into two halves of about equal size.
    half, total, seen = {}, sum(len(enums[k]) for k in order[1:]), 0
    for k in order[1:]:
        half[k] = "EnumsA" if 2 * seen < total else "EnumsB"
        seen += len(enums[k])
    enum_parts = {n: Part(n, f"{spec_name}: operand enumerations, part {n[-1]}", [f"{gen}.Base"])
                  for n in ["EnumsA", "EnumsB"]}
    for k in order:
        rows = enums[k]
        e = enum_parts[half[k]] if k in half else base
        if k in CORE_KINDS:
            e(f"/-- Enumerants of `{k}`; the Lean type is in `LeanSpv.Core.Types`. -/")
            e(f"def {k}.enumerants : List EnumerantInfo := [")
            for i, r in enumerate(rows):
                ps = llist(map(spec, r.get("parameters", [])))
                e(f"  ⟨{lstr(r['name'])}, {r['value']}, {ps}, {caps(r)}⟩" + ("," if i + 1 < len(rows) else "]"))
            e()
            continue
        if category[k] == "BitEnum":
            ty, rows = k + "Bit", [r for r in rows if r["value"]]
            e.enum(ty, rows, "UInt32", f"Flags of the SPIR-V `{k}` mask.")
        else:
            ty = ident(k)
            e.enum(ty, rows, "UInt32", f"SPIR-V `{k}` ({len(rows)} values).")
        e("/-- Extra operands that follow this enumerant. -/")
        e.partial_match(f"def {ty}.params : {ty} → List OperandSpec", params(rows), "[]", len(rows))
        e()
        if k == "Capability":
            fn, doc = "implies", "Capabilities that declaring this one declares as well (direct implications only)."
        else:
            fn, doc = "capabilities", "Capabilities any one of which enables this enumerant; empty if it needs none."
        e(f"/-- {doc} -/")
        e.partial_match(f"def {ty}.{fn} : {ty} → List Capability",
                        [(r["name"], caps(r)) for r in rows if r.get("capabilities")], "[]", len(rows))
        e()
        if k == "Capability":
            e("""/-- Table row for an enumerant of a kind whose Lean type lives in `LeanSpv.Core.Types`. -/
structure EnumerantInfo where
  name         : String
  value        : UInt32
  params       : List OperandSpec
  capabilities : List Capability
  deriving DecidableEq, Repr, Inhabited
""")
        if category[k] == "BitEnum":
            e.mask(k, rows)

    e = params_part = Part("Params", f"{spec_name}: parameters of enumerated operands",
                           [f"{gen}.EnumsA", f"{gen}.EnumsB"])
    e("""/-- Parameters of the bits set in `w`, lowest bit first; `none` if `w` has an undeclared bit. -/
def maskParams? (rows : List (UInt32 × List OperandSpec)) (w : UInt32) : Option (List OperandSpec) :=
  if w &&& ~~~(rows.foldl (fun acc r => acc ||| r.1) 0) = 0 then
    some (rows.flatMap fun r => if w &&& r.1 = 0 then [] else r.2)
  else none
""")
    e("def OperandKind.all : List OperandKind := [")
    for i, k in enumerate(kinds):
        e(f"  .{ident(k['kind'])}" + ("," if i + 1 < len(kinds) else "]"))
    e()
    e("/-- For an enumerated kind: is `w` a declared value, and which parameters follow it?")
    e("`none` means `w` is undeclared, or the kind is not enumerated. -/")
    e("def OperandKind.enumParams? (k : OperandKind) (w : UInt32) : Option (List OperandSpec) :=")
    e("  match k with")
    for k in enums:
        if k in CORE_KINDS:
            rhs = (f"maskParams? ({k}.enumerants.map fun r => (r.value, r.params)) w" if category[k] == "BitEnum"
                   else f"({k}.enumerants.find? (·.value == w)).map (·.params)")
        elif category[k] == "BitEnum":
            rhs = f"maskParams? ({k}Bit.all.map fun b => (b.toWord, b.params)) w"
        else:
            rhs = f"({ident(k)}.ofWord? w).map (·.params)"
        e(f"  | .{ident(k)} => {rhs}")
    e("  | _ => none")
    e()

    e("""/-- Requirements of the bits set in `w`: each needs one capability from its own list. -/
def maskCaps (rows : List (UInt32 × List Capability)) (w : UInt32) : List (List Capability) :=
  rows.filterMap fun r => if w &&& r.1 = 0 ∨ r.2 = [] then none else some r.2
""")
    e("/-- Capability requirements of the operand word `w`: from every list, at least one capability must be")
    e("declared. A value has at most one list; a mask has one for each set bit that needs a capability. -/")
    e("def OperandKind.enumCaps (k : OperandKind) (w : UInt32) : List (List LeanSpv.Grammar.Capability) :=")
    e("  match k with")
    for k in enums:
        fn = "implies" if k == "Capability" else "capabilities"
        if k in CORE_KINDS:
            rows = f"{k}.enumerants.map fun r => (r.value, r.capabilities)"
            rhs = (f"maskCaps ({rows}) w" if category[k] == "BitEnum"
                   else f"(({k}.enumerants.find? (·.value == w)).map fun r => [r.capabilities]).getD []")
        elif category[k] == "BitEnum":
            rhs = f"maskCaps ({k}Bit.all.map fun b => (b.toWord, b.capabilities)) w"
        else:
            rhs = f"(({ident(k)}.ofWord? w).map fun x => [x.{fn}]).getD []"
        e(f"  | .{ident(k)} => {rhs}")
    e("  | _ => []")
    e()

    e = opcodes = Part("Opcodes", f"{spec_name}: instructions", [f"{gen}.Base"])
    insts = canonicalize(core["instructions"], "opname", "opcode")
    classes = list(core["instruction_printing_class"])
    e("/-- Khronos printing class of an instruction. -/")
    e("inductive InstClass where")
    for c in classes:
        e(f"  | {ident(c['tag'])}")
    e("  deriving DecidableEq, Repr, Inhabited")
    e()
    e.enum("Opcode", insts, "UInt16", f"All {len(insts)} instructions of the SPIR-V core grammar.")
    e = operands_part = Part("OpcodeOperands", f"{spec_name}: instruction operands", [f"{gen}.Opcodes"])
    e("namespace Opcode")
    e()
    e("/-- Operand positions, including the result type and result id. -/")
    e.partial_match("def operands : Opcode → List OperandSpec",
                    [(i["name"], llist(map(spec, i["operands"]))) for i in insts if i.get("operands")], "[]", len(insts))
    e()
    for fn, kind in [("hasResultType", "IdResultType"), ("hasResultId", "IdResult")]:
        e(f"def {fn} (o : Opcode) : Bool := o.operands.any (·.kind == .{kind})")
        e()
    e("end Opcode")
    e = info_part = Part("OpcodeInfo", f"{spec_name}: instruction classes, capabilities and versions",
                         [f"{gen}.Opcodes"])
    e("namespace Opcode")
    e()
    e("def instClass : Opcode → InstClass")
    for i in insts:
        e(f"  | .{ident(i['name'])} => .{ident(i['class'])}")
    e()
    e("/-- Capabilities any one of which enables the instruction. -/")
    e.partial_match("def capabilities : Opcode → List Capability",
                    [(i["name"], caps(i)) for i in insts if i.get("capabilities")], "[]", len(insts))
    e()
    e("/-- Extensions that introduce the instruction. -/")
    e.partial_match("def extensions : Opcode → List String",
                    [(i["name"], llist(map(lstr, i["extensions"]))) for i in insts if i.get("extensions")], "[]", len(insts))
    e()

    def version(i):
        v = i.get("version")
        return None if v in (None, "None") else "some (" + ", ".join(v.split(".")) + ")"

    e("/-- First core version `(major, minor)` with the instruction; `none` if only extensions provide it. -/")
    e.partial_match("def sinceVersion : Opcode → Option (Nat × Nat)",
                    [(i["name"], version(i)) for i in insts if version(i)], "none", len(insts))
    e()
    for fn, prefixes, what in [
        ("isType", ("OpType",), "Type declarations: every `OpType*` instruction."),
        ("isConstant", ("OpConstant", "OpSpecConstant"),
         "Constant declarations: every `OpConstant*` and `OpSpecConstant*` instruction."),
    ]:
        e(f"/-- {what} -/")
        e.partial_match(f"def {fn} : Opcode → Bool",
                        [(i["name"], "true") for i in insts if i["name"].startswith(prefixes)], "false", len(insts))
        e()
    e("end Opcode")
    e()

    e = glsl_part = Part("Glsl", "`GLSL.std.450` extended instructions", [f"{gen}.Base"])
    gl = canonicalize(glsl["instructions"], "opname", "opcode")
    e.enum("GlslStd450Op", gl, "UInt32", f"All {len(gl)} instructions of the `GLSL.std.450` extended set.")
    e("def GlslStd450Op.operands : GlslStd450Op → List OperandSpec")
    for i in gl:
        e(f"  | .{ident(i['name'])} => {llist(map(spec, i.get('operands', [])))}")
    e()
    parts = [base, *enum_parts.values(), params_part, opcodes, operands_part, info_part, glsl_part]
    files = {OUT.parent / "Generated" / f"{p.name}.lean": p.finish() for p in parts}
    files[OUT] = ("".join(f"import {gen}.{p.name}\n" for p in parts) + "\n"
                  + DOC.format(title=f"Khronos {spec_name} and `GLSL.std.450` grammar tables", body=UMBRELLA_BODY))
    return files


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="compare with the committed file instead of writing")
    args = ap.parse_args()
    files = generate()
    if args.check:
        stale = [str(p.relative_to(ROOT)) for p, t in files.items()
                 if not p.exists() or p.read_text(encoding="utf-8") != t]
        if stale:
            sys.exit(f"stale: {', '.join(stale)}; rerun scripts/gen_spirv_grammar.py")
        print(f"{len(files)} generated grammar files: up to date")
        return
    for p, t in files.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(t, encoding="utf-8")
        print(f"wrote {p.relative_to(ROOT)} ({t.count(chr(10))} lines)")


if __name__ == "__main__":
    main()
