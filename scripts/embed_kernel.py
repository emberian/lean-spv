#!/usr/bin/env python3
"""Write the Lean file that embeds a compiled shader: its words, the program the lifter makes of it, and the theorem that
the one compiles to the other. With `--valid`, only the words and the theorem that the binary is valid,
in `<Namespace>.lean`.

    python3 scripts/embed_kernel.py [--valid] <file.spv> <Namespace> "<title>" "<command that made the file>" > <Namespace>Binary.lean

Nothing here is trusted: the kernel checks the theorem, and `tests/lift_checks.py` compares the words with the file.
"""
import pathlib, re, struct, subprocess, sys, textwrap

ROOT = pathlib.Path(__file__).resolve().parent.parent
args = [a for a in sys.argv[1:] if a != "--valid"]
valid_only = len(args) < len(sys.argv) - 1
path, name, title, command = pathlib.Path(args[0]), *args[1:4]
WIDTH = 116


def fill(text, indent, first=""):
    # break at spaces only, and not inside a terminator, whose last operand would be read as another field
    text = re.sub(r"term := [^}]*", lambda m: m[0].replace(" ", "\0"), text)
    return textwrap.fill(text, WIDTH, initial_indent=first, subsequent_indent=indent, break_long_words=False, break_on_hyphens=False).replace("\0", " ")


def compact(s):
    s = re.sub(r"LeanSpv\.(Core\.StorageClass|Core\.Scope|Core\.\w+|Simt\.\w+|Cfg\.\w+|Lift\.\w+)\.", ".", s)
    s = re.sub(r"\((\.\w+)\)", r"\1", s)
    access = {(".queueFamily", "0"): "plain", (".workgroup", "16384"): "ldsR", (".workgroup", "8192"): "ldsW",
              (".queueFamily", "16384"): "coherentR", (".queueFamily", "8192"): "coherentW"}
    s = re.sub(r"\{ atomic := false, scope := (\.\w+), sem := \{ bits := (\d+) \}, isPriv := false \}",
               lambda m: access[m.groups()], s)
    s = re.sub(r"\{ idx := (\d+), stride := (\d+), bound := none, signed := (\w+) \}", r"⟨\1, \2, none, \3⟩", s)
    s = re.sub(r"\{ idx := (\d+), stride := (\d+), bound := some \(?(\d+)\)?, signed := (\w+) \}", r"⟨\1, \2, some \3, \4⟩", s)
    s = re.sub(r"\{ result := (\d+), incoming := (\[[^\]]*\]) \}", r"⟨\1, \2⟩", s)
    s = re.sub(r"\{ bits := (\d+) \}", r"⟨\1⟩", s)
    s = re.sub(r"\{ sc := (\.\w+), binding := (\d+), offset := (\d+), ty := (\.\w+) \}", r"⟨\1, \2, \3, \4⟩", s)
    s = re.sub(r"0x([0-9a-f]+)#(\d+)", lambda m: str(int(m[1], 16)), s)
    s = s.replace("merge := .none, ", "").replace("phis := [], ", "").replace("body := [], ", "")
    return re.sub(r"(\.ptrChain [^\]]*\]) none", r"\1", s)


data = path.read_bytes()
words = struct.unpack(f"<{len(data) // 4}I", data)
if len(words) <= 1000:
    literal = "#[\n" + fill(", ".join(map(str, words)), "  ", "  ") + "\n]"
else:  # a long binary as lines of 14 hexadecimal words
    padded = words + (0,) * (-len(words) % 14)
    lines = ("".join(f"{w:08x}" for w in padded[i:i + 14]) for i in range(0, len(padded), 14))
    literal = f"ofLines {len(words)} [\n" + ",\n".join("  0x" + l for l in lines) + "]"
HEAD = f"""import LeanSpv.Verify.ViewLiteral

/-!
# {title} (`LeanSpv.Verify.{name}{"" if valid_only else "Binary"}`)

`words` is `tests/fixtures/{path.name}`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py{" --valid" if valid_only else ""}`.
-/

namespace LeanSpv.Verify.{name}

open LeanSpv.Core %s

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `{command}`. -/
def words : Array UInt32 := {literal}
"""
CHECKED = """embed_view view words

/-- The view passes every check of the complete validator. -/
theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel
"""

if valid_only:
    print(HEAD % "LeanSpv.Binary")
    print(CHECKED)
    print(f"""/-- **The shipped binary is valid**: layout, structured control flow, SSA form, types and interfaces. -/
theorem valid : ∃ m, decodeWords words = .ok m ∧ validateVulkanComplete m = .ok ⟨m, view, .ofView view⟩ ∧ ValidVulkanComplete m view :=
  valid_of_view view_eq checked

#leanspv_verify_axioms valid

end LeanSpv.Verify.{name}""")
    sys.exit()

out = subprocess.run([ROOT / ".lake/build/bin/leanspv-inspect", "--lift-program", path], capture_output=True, text=True, check=True).stdout
blocks, rest = out.split("\n\n")
consts, built_ins, size, buffers = rest.splitlines()
blocks = blocks.splitlines()
text = ",\n".join(fill(compact(b), "    ", "  ") for b in blocks)
coherent = """def coherentR : Access := { sem := .makeVisible }
def coherentW : Access := { sem := .makeAvailable }
"""
print(HEAD % "LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift")
print(f"""/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables{" and `coherent` buffers" if "coherent" in text else ""}. -/
def plain : Access := {{}}
def ldsR : Access := {{ scope := .workgroup, sem := .makeVisible }}
def ldsW : Access := {{ scope := .workgroup, sem := .makeAvailable }}
{coherent if "coherent" in text else ""}
def prog : Prog := ⟨[""")
print(text + "]⟩")
print(f"""
/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
{fill(compact(consts), "      ", "    ")}
  builtIns := {compact(built_ins)}
  localSize := {size}
  buffers := {compact(buffers)}
""")
print(CHECKED)
print("""/-- **The program proved correct is the binary**: `words` satisfies every rule of the complete validator, and lifting it
gives `entry`. -/
theorem binary : CompilesTo words entry := compilesTo_view view_eq checked (by decide +kernel)""")
print(f"""
#leanspv_verify_axioms binary

end LeanSpv.Verify.{name}""")
