"""What the lifter makes of single instructions.

    python3 tests/lifted_cases.py --make    # rebuild tests/lifted with spirv-as

`spirv-val` refuses `relaxed-with-class` and `negative-index`; older versions, and the modules they let pass, do not know
better, and the lifter has to give them their meaning. Each case edits the shader of `complete_cases.py` and says what the lifted program must contain, as regular expressions on
the output of `leanspv-inspect --lift-program`. `run_tests.py` calls `run(check, exe)`.
"""
import pathlib, re, subprocess, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from complete_cases import BASE, VULKAN_MODEL

OUT = pathlib.Path(__file__).resolve().parent / "lifted"
DEVICE = ("OpCapability Int64\n", "OpCapability Int64\nOpCapability VulkanMemoryModel\nOpCapability VulkanMemoryModelDeviceScope\n")
CONST, ATOMIC = "%c264 = OpConstant %u32 264", "%old = OpAtomicIAdd %u32 %p %c1 %c0 %s"
ACC = r"\{ atomic := %s, scope := LeanSpv\.Core\.Scope\.%s, sem := \{ bits := %d \}, isPriv := %s \}"
SWITCH = """OpSelectionMerge %join None
OpSwitch %x %deflt 0 %zero 1 %one
%zero = OpLabel
%y = OpIAdd %u32 %x %c1
OpBranch %deflt
%deflt = OpLabel
OpBranch %one
%one = OpLabel
%z = OpIMul %u32 %x %k
OpBranch %join"""
BRANCH = """OpSelectionMerge %join None
OpBranchConditional %b %then %else
%then = OpLabel
%y = OpIAdd %u32 %x %c1
OpBranch %join
%else = OpLabel
%z = OpIMul %u32 %x %k
OpBranch %join"""
# name: ([(text of the base, its replacement), ...], [expressions that must match], [expressions that must not])
CASES = {
    # both semantics operands of a compare-exchange: Release | UniformMemory, and Relaxed
    "compare-exchange": ([(CONST, CONST + "\n%c68 = OpConstant %u32 68"), (ATOMIC, "%old = OpAtomicCompareExchange %u32 %p %c1 %c68 %c0 %s %c0")],
                         [r"atomicCompareExchange \S+ \S+ \S+ \S+ " + ACC % ("true", "device", 68, "false") + " " + ACC % ("true", "device", 0, "false")], []),
    # a storage class without an ordering has no effect
    "relaxed-with-class": ([(CONST, CONST + "\n%c64 = OpConstant %u32 64"), (ATOMIC, "%old = OpAtomicIAdd %u32 %p %c1 %c64 %s")],
                           [r"atomicRmw .*" + ACC % ("true", "device", 0, "false")], [r"bits := 64"]),
    # indices of a signed type are signed, and a negative constant is not a large element
    "signed-index": ([("%bool = OpTypeBool", "%bool = OpTypeBool\n%i32 = OpTypeInt 32 1"), ("%p = OpAccessChain %pdata %data %c0 %i", "%si = OpBitcast %i32 %i\n%p = OpAccessChain %pdata %data %c0 %si")],
                     [r"ptrChain \d+ \d+ 0 \[\{ idx := \d+, stride := 4, bound := none, signed := true \}\]"], []),
    "negative-index": ([("%bool = OpTypeBool", "%bool = OpTypeBool\n%i32 = OpTypeInt 32 1\n%neg = OpConstant %i32 -1"), ("%p = OpAccessChain %pdata %data %c0 %i", "%p = OpAccessChain %pdata %data %c0 %neg")],
                       [r"ptrChain \d+ \d+ 0 \[\{ idx := \d+, stride := 4, bound := none, signed := true \}\]"], [r"ptrChain \d+ \d+ 17179869180"]),
    "unsigned-index": ([], [r"ptrChain \d+ \d+ 0 \[\{ idx := \d+, stride := 4, bound := none, signed := false \}\]"], [r"signed := true"]),
    # case 0 falls through to default, and that to case 1: a redundant literal puts default between them
    "default-in-the-middle": ([(BRANCH, SWITCH), ("%r = OpPhi %u32 %y %then %z %else", "%r = OpCopyObject %u32 %x")],
                              [r"Term\.switch \d+ (\d+) \[\(0, \d+\), \(2, \1\), \(1, \d+\)\]"], []),
    # the first set of memory operands is for the target, the second for the source
    "copy-memory": ([DEVICE, VULKAN_MODEL[1], ("OpStore %p %f", "OpCopyMemory %p %p MakePointerAvailable|NonPrivatePointer %c2 MakePointerVisible|NonPrivatePointer %c1\nOpStore %p %f")],
                    [r"load \d+ \d+ " + ACC % ("false", "device", 0x4000, "false"), r"store \d+ \d+ " + ACC % ("false", "workgroup", 0x2000, "false")], []),
    # one set is for both
    "copy-memory-one-set": ([DEVICE, VULKAN_MODEL[1], ("OpStore %p %f", "OpCopyMemory %p %p MakePointerAvailable|MakePointerVisible|NonPrivatePointer %c2 %c1\nOpStore %p %f")],
                            [r"load \d+ \d+ " + ACC % ("false", "device", 0x4000, "false"), r"store \d+ \d+ " + ACC % ("false", "workgroup", 0x2000, "false")], []),
}


def make():
    OUT.mkdir(exist_ok=True)
    for name, (edits, *_) in CASES.items():
        text = BASE
        for old, new in edits:
            assert text.count(old) == 1, (name, old)
            text = text.replace(old, new)
        asm = OUT / f"{name}.spvasm"
        asm.write_text(text)
        subprocess.run(["spirv-as", "--target-env", "vulkan1.3", asm, "-o", asm.with_suffix(".spv")], check=True)


def run(check, exe):
    for name, (_, want, avoid) in CASES.items():
        p = subprocess.run([exe, "--lift-program", OUT / f"{name}.spv"], capture_output=True, text=True, timeout=60)
        check(p.returncode == 0, f"lifted {name}: {p.stderr.strip()}")
        for w in want:
            check(re.search(w, p.stdout), f"lifted {name}: no match for {w}")
        for a in avoid:
            check(not re.search(a, p.stdout), f"lifted {name}: matches {a}")
    return len(CASES)


if __name__ == "__main__":
    if sys.argv[1:] == ["--make"]:
        make()
    else:
        sys.exit(__doc__)
