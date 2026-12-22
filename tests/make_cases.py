#!/usr/bin/env python3
"""Build `tests/cases`: small modules, each about one validation rule, with the verdicts of SPIRV-Tools.

    python3 tests/make_cases.py

Needs `spirv-as` and `spirv-val`. Writes `<case>.spvasm` (where the assembler can express it),
`<case>.spv` and `expected.json`. Nothing here uses the Lean code.
"""
import json, pathlib, struct, subprocess, tempfile

OUT = pathlib.Path(__file__).resolve().parent / "cases"
SIZE = "OpExecutionMode %main LocalSize 1 1 1"
cases = []


def module(caps="", types="", mode=SIZE, memory="Logical GLSL450", ext="", dec="", body="", base="Shader"):
    lines = [f"OpCapability {c}" for c in [*base.split(), *caps.split()]]
    lines += [f'OpExtension "{e}"' for e in ext.split()]
    lines += [f"OpMemoryModel {memory}", 'OpEntryPoint GLCompute %main "main"', mode, *dec.split("\n"),
              "%void = OpTypeVoid", "%fn = OpTypeFunction %void", *types.split("\n"),
              "%main = OpFunction %void None %fn", "%entry = OpLabel", *body.split("\n"), "OpReturn", "OpFunctionEnd"]
    return "\n".join(l.strip() for l in lines if l.strip()) + "\n"


def case(name, asm, error="", env="vulkan1.2", stricter=False, version="spv1.5"):
    """`error`: what our message must contain when the module is refused. `stricter`: we refuse it under
    `--vulkan` although this spirv-val does not."""
    cases.append((name, asm, error, env, stricter, version))


# Integer and floating-point widths.
for name, ty, caps in [("int8", "OpTypeInt 8 0", "Int8 StorageBuffer8BitAccess UniformAndStorageBuffer8BitAccess StoragePushConstant8"),
                       ("int16", "OpTypeInt 16 0", "Int16 StorageBuffer16BitAccess UniformAndStorageBuffer16BitAccess StoragePushConstant16 StorageInputOutput16"),
                       ("int64", "OpTypeInt 64 0", "Int64 Int64Atomics"),
                       ("float16", "OpTypeFloat 16", "Float16 StorageBuffer16BitAccess UniformAndStorageBuffer16BitAccess StoragePushConstant16 StorageInputOutput16"),
                       ("float64", "OpTypeFloat 64", "Float64")]:
    case(f"{name}-none", module(types=f"%t = {ty}"), "needs one of the capabilities")
    for c in caps.split():
        case(f"{name}-{c}", module(c, f"%t = {ty}"))
case("int16-wrong-capability", module("Float16", "%t = OpTypeInt 16 0"), "needs one of the capabilities")
for ty in ["OpTypeInt 0 0", "OpTypeFloat 80"]:
    case("width-" + ty.split()[0][6:].lower() + ty.split()[1], module(types=f"%t = {ty}"), "cannot have width")
case("width-int7", module(types="%t = OpTypeInt 7 0"), "needs one of the capabilities [ArbitraryPrecisionIntegersALTERA]")
case("float16-extension", module(types="%t = OpTypeFloat 16", ext="SPV_AMD_gpu_shader_half_float"))

# Direction of implication: Tessellation, Geometry -> Shader -> Matrix, and not back.
MATRIX = "%f = OpTypeFloat 32\n%v = OpTypeVector %f 2\n%m = OpTypeMatrix %v 2"
case("implied-Tessellation-Shader", module(base="Tessellation", types=MATRIX))
case("implied-Geometry-Shader", module(base="Geometry", types=MATRIX))
case("not-implied-Matrix-Shader", module(base="Matrix", types=MATRIX), "OpMemoryModel with MemoryModel 1 needs one of the capabilities [Shader]")
case("not-implied-Shader-SampleRateShading", module(types="%f = OpTypeFloat 32\n%s = OpTypeStruct %f",
     dec="OpMemberDecorate %s 0 BuiltIn SampleId\nOpDecorate %s Block"), "needs one of the capabilities [SampleRateShading]")
for b in ["PointSize", "ClipDistance", "CullDistance"]:
    case(f"builtin-mention-{b}", module(types="%f = OpTypeFloat 32\n%s = OpTypeStruct %f",
         dec=f"OpMemberDecorate %s 0 BuiltIn {b}\nOpDecorate %s Block"))

# Subgroup instructions and group operations.
SUB = "%u = OpTypeInt 32 0\n%b = OpTypeBool\n%sg = OpConstant %u 3\n%u1 = OpConstant %u 1\n%u4 = OpTypeVector %u 4\n%t = OpConstantTrue %b"
BALLOT = "%x = OpGroupNonUniformBallot %u4 %sg %t"
ELECT = "%y = OpGroupNonUniformElect %b %sg"
case("ballot-GroupNonUniformBallot", module("GroupNonUniformBallot", SUB, body=ELECT + "\n" + BALLOT))
case("ballot-only-GroupNonUniform", module("GroupNonUniform", SUB, body=BALLOT), "OpGroupNonUniformBallot needs one of the capabilities [GroupNonUniformBallot]")
case("ballot-none", module(types=SUB, body=BALLOT), "OpGroupNonUniformBallot needs one of")
case("scan-GroupNonUniformArithmetic", module("GroupNonUniformArithmetic", SUB, body="%x = OpGroupNonUniformIAdd %u %sg ExclusiveScan %u1"))
case("clustered-without-capability", module("GroupNonUniformArithmetic", SUB, body="%x = OpGroupNonUniformIAdd %u %sg ClusteredReduce %u1 %u1"),
     "needs one of the capabilities [GroupNonUniformClustered]")
case("amd-ballot-extension", module(types=SUB, ext="SPV_AMD_shader_ballot", body="%x = OpGroupIAddNonUniformAMD %u %sg InclusiveScan %u1"))
case("wide-arithmetic-none", module(types="%q = OpTypeInt 64 0\n%q1 = OpConstant %q 1", body="%x = OpIAdd %q %q1 %q1"),
     "OpTypeInt of width 64 needs one of the capabilities [Int64]")

# Addressing and memory models.
PSB, VMM = "PhysicalStorageBufferAddresses", "VulkanMemoryModel"
case("addressing-psb64", module(PSB, memory="PhysicalStorageBuffer64 GLSL450"))
case("addressing-psb64-no-capability", module(memory="PhysicalStorageBuffer64 GLSL450"), f"needs one of the capabilities [{PSB}]")
case("addressing-psb-capability-only", module(PSB))
case("addressing-physical64", module("Addresses", memory="Physical64 GLSL450"), "Vulkan: addressing model Physical64")
case("memory-vulkan", module(VMM, memory="Logical Vulkan"))
case("memory-vulkan-no-capability", module(memory="Logical Vulkan"), f"needs one of the capabilities [{VMM}]")

# Workgroup size.
NUM = "%u = OpTypeInt 32 0\n%u0 = OpConstant %u 0\n%u2 = OpConstant %u 2\n%un = OpConstantNull %u\n%us = OpSpecConstant %u 4\n%u3 = OpTypeVector %u 3\n"
WS = dict(mode="", dec="OpDecorate %size BuiltIn WorkgroupSize")
ZERO = "workgroup dimension that is zero"
case("size-literal", module(mode="OpExecutionMode %main LocalSize 8 4 1"))
case("size-none", module(mode=""), "has no LocalSize")
case("size-literal-zero", module(mode="OpExecutionMode %main LocalSize 8 0 1"), ZERO, stricter=True)
case("size-id", module(types=NUM, mode="OpExecutionModeId %main LocalSizeId %u2 %us %u2"), env="vulkan1.3")
case("size-id-zero", module(types=NUM, mode="OpExecutionModeId %main LocalSizeId %u2 %u0 %u2"), ZERO, env="vulkan1.3", stricter=True)
case("size-id-null", module(types=NUM, mode="OpExecutionModeId %main LocalSizeId %u2 %un %u2"), ZERO, env="vulkan1.3", stricter=True)
case("size-builtin", module(types=NUM + "%size = OpConstantComposite %u3 %u2 %u2 %u2", **WS))
case("size-builtin-spec", module(types=NUM + "%size = OpSpecConstantComposite %u3 %us %u2 %us", **WS))
case("size-builtin-zero", module(types=NUM + "%size = OpConstantComposite %u3 %u2 %u0 %u2", **WS), ZERO, stricter=True)


def switch(order, bits):
    """A switch whose selector is computed in another block. `order` lists the blocks as they stand in
    the file; the assembler refuses a selector that has no type yet, so these are built from words."""
    inst = lambda op, *a: [len(a) + 1 << 16 | op, *a]
    lit = lambda v: [v & 0xFFFFFFFF, v >> 32] if bits == 64 else [v]
    label = 1 << 32 if bits == 64 else 9
    main = list(struct.unpack("<2I", b"main\0\0\0\0"))
    w = [0x07230203, 0x00010500, 0, 40, 0, *inst(17, 1), *(inst(17, 11) if bits == 64 else []), *inst(14, 0, 1),
         *inst(15, 5, 3, *main), *inst(16, 3, 17, 1, 1, 1), *inst(19, 1), *inst(33, 2, 1), *inst(21, 4, bits, 0),
         *inst(43, 4, 7, *lit(5)), *inst(43, 4, 8, *lit(label)), *inst(54, 1, 3, 0, 2)]
    blocks = {
        "entry": inst(248, 10) + inst(249, 12),                                            # branch to `define`
        "define": inst(248, 12) + inst(128, 4, 20, 7, 8) + inst(249, 11),                  # %20 = OpIAdd %7 %8
        "switch": inst(248, 11) + inst(247, 15, 0) + inst(251, 20, 13, *lit(label), 14),   # OpSwitch %20 %13 label %14
        "targets": inst(248, 13) + inst(249, 15) + inst(248, 14) + inst(249, 15) + inst(248, 15) + inst(253)}
    for b in order.split():
        w += blocks[b]
    return w + inst(56)


for bits in (32, 64):
    case(f"switch{bits}-selector-before", switch("entry define switch targets", bits))
    # Section 2.16.1 puts a block before every block it dominates, so a selector cannot come later.
    case(f"switch{bits}-selector-after", switch("entry switch targets define", bits),
         "OpSwitch has literals whose width depends on id 20, which is not defined before it")


def main():
    OUT.mkdir(exist_ok=True)
    for p in OUT.glob("*.spv*"):
        p.unlink()
    expected = {}
    for name, asm, error, env, stricter, version in cases:
        spv = OUT / f"{name}.spv"
        if isinstance(asm, str):
            (OUT / f"{name}.spvasm").write_text(asm)
            subprocess.run(["spirv-as", "--preserve-numeric-ids", "--target-env", version, str(OUT / f"{name}.spvasm"), "-o", str(spv)], check=True)
        else:
            spv.write_bytes(struct.pack(f"<{len(asm)}I", *asm))
        row = dict(error=error, stricter=stricter)
        for key, target in [("universal", "spv1.6"), ("vulkan", env)]:
            r = subprocess.run(["spirv-val", "--target-env", target, str(spv)], capture_output=True, text=True)
            row[key] = dict(env=target, ok=r.returncode == 0, message=r.stderr.split("\n")[0])
        expected[name] = row
        assert (error == "") == (row["vulkan"]["ok"] and not stricter), (name, row)
    (OUT / "expected.json").write_text(json.dumps(expected, indent=1, sort_keys=True) + "\n")
    print(f"{len(cases)} cases")


if __name__ == "__main__":
    main()
