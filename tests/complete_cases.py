#!/usr/bin/env python3
"""Small modules about the rules that only `--vulkan-full` checks.

    python3 tests/complete_cases.py --make    # rebuild tests/complete with spirv-as and spirv-val

Each case edits one valid shader. `tests/complete/expected.json` records the verdict of `spirv-val`, and what our message
must contain; `run_tests.py` calls `run(check, exe)`, which asks `spirv-val` again if it is installed.
"""
import json, pathlib, shutil, subprocess, sys

OUT = pathlib.Path(__file__).resolve().parent / "complete"
BASE = """OpCapability Shader
OpCapability GroupNonUniform
OpCapability GroupNonUniformArithmetic
OpCapability Int64
OpMemoryModel Logical GLSL450
OpEntryPoint GLCompute %main "main" %index %data %lds %push
OpExecutionMode %main LocalSize 4 1 1
OpDecorate %index BuiltIn LocalInvocationIndex
OpDecorate %arr ArrayStride 4
OpDecorate %block Block
OpMemberDecorate %block 0 Offset 0
OpDecorate %data DescriptorSet 0
OpDecorate %data Binding 0
OpDecorate %pc Block
OpMemberDecorate %pc 0 Offset 0
%void = OpTypeVoid
%fn = OpTypeFunction %void
%u32 = OpTypeInt 32 0
%u64 = OpTypeInt 64 0
%bool = OpTypeBool
%in = OpTypePointer Input %u32
%index = OpVariable %in Input
%arr = OpTypeRuntimeArray %u32
%block = OpTypeStruct %arr
%pblock = OpTypePointer StorageBuffer %block
%data = OpVariable %pblock StorageBuffer
%pdata = OpTypePointer StorageBuffer %u32
%plds = OpTypePointer Workgroup %u32
%lds = OpVariable %plds Workgroup
%pc = OpTypeStruct %u32
%ppc = OpTypePointer PushConstant %pc
%pcu = OpTypePointer PushConstant %u32
%push = OpVariable %ppc PushConstant
%c0 = OpConstant %u32 0
%c1 = OpConstant %u32 1
%c2 = OpConstant %u32 2
%c3 = OpConstant %u32 3
%c264 = OpConstant %u32 264
%long = OpConstant %u64 5
%helper = OpTypeFunction %u32 %u32
%main = OpFunction %void None %fn
%entry = OpLabel
%i = OpLoad %u32 %index
%p = OpAccessChain %pdata %data %c0 %i
%x = OpLoad %u32 %p
%q = OpAccessChain %pcu %push %c0
%k = OpLoad %u32 %q
%b = OpULessThan %bool %x %k
OpSelectionMerge %join None
OpBranchConditional %b %then %else
%then = OpLabel
%y = OpIAdd %u32 %x %c1
OpBranch %join
%else = OpLabel
%z = OpIMul %u32 %x %k
OpBranch %join
%join = OpLabel
%r = OpPhi %u32 %y %then %z %else
%s = OpGroupNonUniformIAdd %u32 %c3 Reduce %r
OpControlBarrier %c2 %c2 %c264
%old = OpAtomicIAdd %u32 %p %c1 %c0 %s
%f = OpFunctionCall %u32 %twice %s
OpStore %p %f
OpBranch %head
%head = OpLabel
%n = OpPhi %u32 %c0 %join %m %cont
%t = OpULessThan %bool %n %c3
OpLoopMerge %done %cont None
OpBranchConditional %t %body %done
%body = OpLabel
OpBranch %cont
%cont = OpLabel
%m = OpIAdd %u32 %n %c1
OpBranch %head
%done = OpLabel
OpReturn
OpFunctionEnd
%twice = OpFunction %u32 None %helper
%a = OpFunctionParameter %u32
%te = OpLabel
%d = OpIAdd %u32 %a %a
OpReturnValue %d
OpFunctionEnd
"""
FOUR = ("%c264 = OpConstant %u32 264", "%c264 = OpConstant %u32 264\n%c4 = OpConstant %u32 4")
VULKAN_MODEL = [("OpCapability Int64", "OpCapability Int64\nOpCapability VulkanMemoryModel"), ("Logical GLSL450", "Logical Vulkan")]
# `spirv-val` accepts these. The memory model has no synchronization at invocation scope, and the semantics here reads the
# lane operand of a shuffle as 32 bits.
STRICTER = {"atomic-invocation-scope", "shuffle-wide-index"}
# Versions of `spirv-val` before the rule VUID-StandaloneSpirv-MemorySemantics-10870 accept this.
NEW_RULE = {"atomic-release-without-class"}
# name: ([(text of the base, its replacement), ...], what our message must contain), or with one replacement: (line of the base, its replacement, what our message must contain)
CASES = {
    "valid": ("", "", ""),
    # SSA
    "use-not-dominated": ("%s = OpGroupNonUniformIAdd %u32 %c3 Reduce %r", "%s = OpGroupNonUniformIAdd %u32 %c3 Reduce %y", "whose definition does not dominate it"),
    "use-before-definition": ("%m = OpIAdd %u32 %n %c1", "%w = OpIAdd %u32 %m %c1\n%m = OpIAdd %u32 %n %c1", "whose definition does not dominate it"),
    "phi-missing-predecessor": ("%r = OpPhi %u32 %y %then %z %else", "%r = OpPhi %u32 %y %then", "WellFormed"),
    "phi-extra-parent": ("%r = OpPhi %u32 %y %then %z %else", "%r = OpPhi %u32 %y %then %z %else %x %entry", "WellFormed"),
    "phi-value-not-available": ("%r = OpPhi %u32 %y %then %z %else", "%r = OpPhi %u32 %y %then %y %else", "where it is not available"),
    "phi-type": ("%r = OpPhi %u32 %y %then %z %else", "%r = OpPhi %u32 %long %then %z %else", "OpPhi (id"),
    # control flow
    "cross-branch-into-loop": ("%z = OpIMul %u32 %x %k\nOpBranch %join", "%z = OpIMul %u32 %x %k\nOpBranch %cont", "is not structured"),
    "branch-without-merge": ("OpSelectionMerge %join None\n", "", "is not structured"),
    "shared-merge-block": ("OpLoopMerge %done %cont None", "OpLoopMerge %cont %cont None", "is not structured"),
    # storage classes and pointers
    "access-chain-storage-class": ("%p = OpAccessChain %pdata %data %c0 %i", "%p = OpAccessChain %plds %data %c0 %i", "OpAccessChain (id"),
    "access-chain-past-struct": ("%p = OpAccessChain %pdata %data %c0 %i", "%p = OpAccessChain %pdata %data %c1 %i", "OpAccessChain (id"),
    "access-chain-dynamic-struct": ("%p = OpAccessChain %pdata %data %c0 %i", "%p = OpAccessChain %pdata %data %i %c0", "OpAccessChain (id"),
    "variable-storage-class": ("%lds = OpVariable %plds Workgroup", "%lds = OpVariable %plds Private", "OpVariable (id"),
    "store-to-push-constant": ("OpStore %p %f", "OpStore %q %f", "a storage class that can be written"),
    "atomic-on-push-constant": ("%old = OpAtomicIAdd %u32 %p %c1 %c0 %s", "%old = OpAtomicIAdd %u32 %q %c1 %c0 %s", "OpAtomicIAdd (id"),
    # types of instructions
    "add-widths": ("%y = OpIAdd %u32 %x %c1", "%y = OpIAdd %u32 %x %long", "OpIAdd (id"),
    "add-boolean": ("%y = OpIAdd %u32 %x %c1", "%y = OpIAdd %u32 %x %b", "OpIAdd (id"),
    "branch-on-integer": ("OpBranchConditional %b %then %else", "OpBranchConditional %x %then %else", "the condition must be a Boolean"),
    "load-type": ("%x = OpLoad %u32 %p", "%x = OpLoad %u64 %p", "OpLoad (id"),
    "store-type": ("OpStore %p %f", "OpStore %p %long", "OpStore: "),
    "call-argument": ("%f = OpFunctionCall %u32 %twice %s", "%f = OpFunctionCall %u32 %twice %long", "OpFunctionCall (id"),
    "return-type": ("OpReturnValue %d", "OpReturnValue %long", "the function returns another type"),
    "group-scope": ("%s = OpGroupNonUniformIAdd %u32 %c3 Reduce %r", "%s = OpGroupNonUniformIAdd %u32 %c2 Reduce %r", "whose scope must be Subgroup"),
    "barrier-scope-not-constant": ("OpControlBarrier %c2 %c2 %c264", "OpControlBarrier %c2 %x %c264", "must be constants that Vulkan allows"),
    # atomics and barriers
    "atomic-invocation-scope": ([FOUR, ("%old = OpAtomicIAdd %u32 %p %c1 %c0 %s", "%old = OpAtomicIAdd %u32 %p %c4 %c0 %s")], "a constant scope and constant semantics"),
    "barrier-invocation-scope": ([FOUR, ("OpControlBarrier %c2 %c2 %c264", "OpControlBarrier %c2 %c4 %c264")], "must be constants that Vulkan allows"),
    "atomic-release-without-class": ([FOUR, ("%old = OpAtomicIAdd %u32 %p %c1 %c0 %s", "%old = OpAtomicIAdd %u32 %p %c1 %c4 %s")], "a constant scope and constant semantics"),
    "barrier-acquire-make-available": ([*VULKAN_MODEL, ("%c264 = OpConstant %u32 264", "%c264 = OpConstant %u32 0x2102")], "must be constants that Vulkan allows"),
    "barrier-release-make-visible": ([*VULKAN_MODEL, ("%c264 = OpConstant %u32 264", "%c264 = OpConstant %u32 0x4104")], "must be constants that Vulkan allows"),
    "shuffle-wide-index": ([("OpCapability Int64", "OpCapability Int64\nOpCapability GroupNonUniformShuffle"), ("%s = OpGroupNonUniformIAdd %u32 %c3 Reduce %r", "%s = OpGroupNonUniformShuffle %u32 %c3 %r %long")], "do not fit the subgroup operation"),
    # local variables and copies
    "variable-in-loop": ([("%long = OpConstant", "%pf = OpTypePointer Function %u32\n%long = OpConstant"), ("%m = OpIAdd %u32 %n %c1", "%v = OpVariable %pf Function\n%m = OpIAdd %u32 %n %c1")], "is not declared in the entry block"),
    "copy-memory-operands": ([("OpStore %p %f", "OpCopyMemory %p %p Aligned 4 Aligned 4\nOpStore %p %f")], ""),
    # module level and interface
    "function-type": ("%main = OpFunction %void None %fn", "%main = OpFunction %u32 None %fn", "does not have the type it names"),
    "vector-of-64": ("%bool = OpTypeBool", "%bool = OpTypeBool\n%big = OpTypeVector %u32 7", "OpTypeVector (id"),
    "duplicate-type": ("%bool = OpTypeBool", "%bool = OpTypeBool\n%again = OpTypeInt 32 0", "declared twice"),
    "no-binding": ("OpDecorate %data Binding 0\n", "", "lacks decorations"),
    "no-offset": ("OpMemberDecorate %block 0 Offset 0\n", "", "lacks decorations"),
    "no-block": ("OpDecorate %block Block\n", "", "lacks decorations"),
    "interface-incomplete": ('"main" %index %data %lds %push', '"main" %index %lds %push', "used but not in the interface"),
    "recursion": ("%d = OpIAdd %u32 %a %a", "%d = OpFunctionCall %u32 %twice %a", "calls itself"),
}


def verdict(path):
    p = subprocess.run(["spirv-val", "--target-env", "vulkan1.3", path], capture_output=True, text=True)
    return p.returncode == 0, (p.stderr + p.stdout).split("\n")[0]


def make():
    OUT.mkdir(exist_ok=True)
    expected = {}
    for name, (*edits, error) in CASES.items():
        text = BASE
        for old, new in edits[0] if len(edits) == 1 else [edits] if edits[0] else []:
            assert text.count(old) == 1, name
            text = text.replace(old, new)
        asm, spv = OUT / f"{name}.spvasm", OUT / f"{name}.spv"
        asm.write_text(text)
        subprocess.run(["spirv-as", "--target-env", "vulkan1.3", asm, "-o", spv], check=True)
        ok, message = verdict(spv)
        expected[name] = dict(ok=not error, error=error, spirv_val=message, spirv_val_ok=ok)
        assert ok == (not error or name in STRICTER), f"{name}: spirv-val: {ok} {message}"
    (OUT / "expected.json").write_text(json.dumps(expected, indent=1) + "\n")


def run(check, exe):
    expected = json.loads((OUT / "expected.json").read_text())
    names = sorted(expected)
    check(names == sorted(p.stem for p in OUT.glob("*.spv")), "tests/complete: expected.json names other files")
    out = {}
    for flag in "--vulkan", "--vulkan-full":
        p = subprocess.run([exe, "--json", flag, *(OUT / f"{n}.spv" for n in names)], capture_output=True, text=True, timeout=60)
        out[flag] = [json.loads(l) for l in p.stdout.splitlines()]
        check(len(out[flag]) == len(names), f"tests/complete {flag}: {len(out[flag])} reports")
    again = shutil.which("spirv-val")
    for n, before, got in zip(names, *out.values()):
        want = expected[n]
        check(before["ok"], f"complete {n}: already refused by --vulkan: {before.get('error')}")
        check(got["ok"] == want["ok"] and want["error"] in got.get("error", ""), f"complete {n}: wanted '{want['error']}', got {got.get('error')}")
        if again and n not in NEW_RULE:
            check(verdict(OUT / f"{n}.spv")[0] == want["spirv_val_ok"], f"complete {n}: spirv-val has changed its mind")
    return len(names)


if __name__ == "__main__":
    if sys.argv[1:] == ["--make"]:
        make()
    else:
        sys.exit(__doc__)
