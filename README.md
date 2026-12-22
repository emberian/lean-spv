# `lean-spv`: Mechanized SPIR-V 1.6, Structured SIMT Reconvergence, `SIMT-Step` Subgroups, and the Vulkan Memory Model in Lean 4

`lean-spv` is a self-contained Lean 4 formalization of the Khronos SPIR-V 1.6 compute intermediate representation and Vulkan execution & memory consistency model, built directly from the authoritative machine-readable specifications:

1. **`LeanSpv.Grammar` & `LeanSpv.Binary`** — Complete SPIR-V 1.6 opcode, capability, decoration, built-in, and operand tables generated mechanically from Khronos's official `spirv.core.grammar.json` + verified binary `.spv` (`Array UInt32`) decoder/encoder with round-trip injectivity theorems (`decodeWords (encodeWords m) = .ok m`), a validator for §2.4 layout, ids, blocks and capabilities (`validate_sound`), the requirements of the Vulkan environment (`validateVulkan_sound`), and the `leanspv-inspect` command.
2. **`LeanSpv.Cfg`** — Mechanization of SPIR-V §3.11 structured control flow (`OpSelectionMerge`, `OpLoopMerge`, `OpPhi`, dominance & post-dominance), porting Klimis, Wickerson & Donaldson (*"Taking Back Control in an Intermediate Representation for GPU Computing"*, POPL 2023, `vendor/imperial-popl23/StructuredDominanceCFG.als`).
3. **`LeanSpv.Simt`** — Multi-wave / Wave32 operational semantics with Dynamic Basic Blocks, non-uniform subgroup collectives (`OpGroupNonUniform*` shuffles, ballots, reductions, scans), byte-granular memory (8- to 64-bit members, vectors and structures in one buffer, `PhysicalStorageBuffer64` addresses), function calls, and explicit SPIR-V undefined-behavior detection (among it control barriers that some invocations do not reach), porting Chen, Rehman, Martínez & Sorensen (*"SIMT-Step Execution: A Flexible Operational Semantics for GPU Subgroup Behavior"*, PLDI 2026, `vendor/simt-step-pldi26/`).
4. **`LeanSpv.Memory`** — Mechanization of the official Khronos Vulkan + SPIR-V scoped weak memory consistency model (`vendor/khronos/spirv.als`, CC-BY 4.0, and `vendor/dat3m/vulkan*.cat`, MIT), including storage-class semantics, hierarchical scopes (`Invocation`, `Subgroup`, `Workgroup`, `QueueFamily`, `Device`), availability/visibility domain chains, control-barrier dynamic instances, data-race freedom (DRF) confluence theorems, and executable litmus verification.

5. **`LeanSpv.Lift`** — Types, decorations and std430 layouts of binary modules, SSA dominance, structured control flow and typing (`checkSsaAndCfg_sound`), and a lifter from `GLCompute` entry points to `Simt` programs with an executor that is proved to follow the semantics (`run_sound`). The tests run lifted production shaders (a Reed-Solomon coder and a BLAKE3 lattice hash) and compare every output byte with independent implementations.
6. **`LeanSpv.Vulkan`** — Whole dispatches: every subgroup runs under a SIMT-Step policy, and the union of their events with the host's is a consistent execution of the memory model. Kernels that conflict only across barrier epochs are race-free and deterministic (`epoch_disjoint_dispatch_raceFree_and_deterministic`). `AllReduce` proves a compiled shader that sums across subgroups correct in all executions (`allReduce_correct`); `Teeth` shows the races that appear without the right barrier.

7. **`LeanSpv.Verify`** — Theorems about `.spv` files. `compile` decodes, validates and lifts the words of a binary inside the Lean kernel, so the program a theorem runs is known to be the binary's. `kernel_sound` reduces the safety of a whole dispatch to conditions on one invocation at a time: its run finishes, it meets the other lanes at the same collectives and barriers, and it writes only words it owns in the current barrier epoch. Then, under every subgroup model, no execution is undefined, no consistent execution has a data race, and reads return the last write of an earlier epoch. `VerifiedKernels` applies this to two shaders compiled by `glslc -O`: a sum of 64 words by two Wave32 `subgroupAdd`s and shared memory (`subgroupReduce_verified`), and the addition of four partial LtHashes as 16-bit integers across four waves (`lthashReduce_verified`); the host reads the specified values in every execution. `KernelTeeth` shows a data race in the first shader compiled without its barrier, and undefined behaviour in shaders that use a barrier or a shuffle in divergent control flow.

- **`LeanSpv.Emit`** — A module builder that writes SPIR-V 1.5 and 1.6 binaries without a GLSL front end. Every module it returns decodes back to itself and numbers its results `1 … bound - 1`, each once (`buildRawModule_decodeBytes`, `buildRawModule_ids_unique_and_bounded`). `emitSimtProg` writes a `Simt` program as a compute shader.
- **`LeanSpv.Sbpf`** — A compiler from flat sBPF bytecode, with arbitrary jumps, to 32-lane Vulkan compute shaders, proved down to the bytes of the `.spv` file.
  - *Structurizer.* `structurize` turns any flat program into structured control flow. It recognizes conditionals and loops, which need no dispatch, and runs the rest (loops with several entries, crossing jumps) as cases of a dispatch loop. For every program that the verifier accepts and whose ids fit into 32 bits, the structured program ends as the flat one does: same status, and unless the lane ran out of compute units the same registers, memory and remaining units (`structurize_refines`, `structurizeSbpf_runnable`).
  - *Compiler.* For all inputs and every SIMT-Step policy, the compiled `Simt` program is in SSA form, has no undefined behaviour and no data race, and leaves in each lane's record the final state of the sBPF machine (`compileSbpf_ssa`, `compileSbpf_safe_all_policies`, `compileSbpf_raceFree`, `compileSbpf_refines_sbpf`).
  - *Binary.* The compiler reads its own output back and returns bytes only if a proved checker finds that they decode, pass `validateVulkan`, have structured control flow, and lift to the compiled program up to names (`emitSimtBytes_sound`, `welded_finishes`, `welded_ends`). `compileFlatSbpfBytes_vulkan_refines_flat` (and `compileSbpfBytes_vulkan_refines_sbpf` for structured programs) is the result for these bytes: in every dispatch, for any number of workgroups, any subgroup size, every SIMT-Step policy and every execution that is consistent in the Vulkan memory model, there is no undefined behaviour and no data race, and the host reads from each record the final state of the sBPF machine.
  - *Not proved:* that the check accepts every compiled program, and with it that every output of the structurizer obeys the structured control-flow rules. If the check refuses, there are no bytes. It accepted all programs in `tests/test_emit_sbpf.py`, which also runs the shaders on Vulkan drivers.
  - *Machine.* 64-bit loads and stores of one memory window; no calls, syscalls or narrower accesses.

Zero `sorry`, zero custom `axiom`s, zero `bv_decide`, and zero `native_decide` across all proof modules (`python3 scripts/check_no_sins.py`).

## Building and testing

```
lake build && lake exe leanspv-inspect tests/fixtures/tr_naive.spv
python3 scripts/gen_spirv_grammar.py --check   # generated tables match the vendored JSON
python3 tests/run_tests.py                     # fixtures, rule cases, grammar tables, malformed modules
python3 tests/test_emit_sbpf.py                 # builder, structurizer and sBPF compiler; uses spirv-val and Vulkan if present
python3 tests/fuzz_against_spirv_val.py --exe .lake/build/bin/leanspv-inspect tests/fixtures/tr_naive.spv
```

The last one needs `spirv-val`; `--vulkan` compares `leanspv-inspect --vulkan` with the Vulkan environment.
`validate` does not check types or dominance, and definition before use only for ids that fix the width of a literal.

## Upstream Specification Attributions (`vendor/`)

- `vendor/khronos/spirv.core.grammar.json` & `extinst.glsl.std.450.grammar.json`: Copyright The Khronos Group Inc. (`KhronosGroup/SPIRV-Headers`, MIT/Modified Khronos License, see `vendor/khronos/LICENSE`).
- `vendor/khronos/spirv.als`: Official Khronos Vulkan + SPIR-V Memory Model, Copyright 2017–2019 The Khronos Group Inc. (`KhronosGroup/Vulkan-MemoryModel`, Creative Commons Attribution 4.0 International, CC-BY 4.0).
- `vendor/dat3m/`: `vulkan.cat`, `vulkan-common.cat`, `vulkan-chains.cat` & Vulkan litmus tests from Dat3M / Dartagnan (`hernanponcedeleon/Dat3M`, MIT License, see `vendor/dat3m/LICENSE`).
- `vendor/imperial-popl23/StructuredDominanceCFG.als`: SPIR-V Structured Dominance CFG Alloy specification by Vasileios Klimis, Jack Clark, Alan Baker, David Neto, John Wickerson, and Alastair F. Donaldson (`mc-imperial/spirv-control-flow`, POPL 2023, Apache-2.0 License, see `vendor/imperial-popl23/LICENSE`).
- `vendor/simt-step-pldi26/`: TLA+ specifications of SIMT-Step subgroup operational semantics by Zheyuan Chen, Naomi Rehman, Guido Martínez, and Tyler Sorensen (`ArberSephirotheca/gpu-subgroup_semantics-TLAPlus`, PLDI 2026, BSD-3-Clause License, see `vendor/simt-step-pldi26/LICENSE`).

## License

`lean-spv` is dual-licensed under the terms of both the MIT license ([LICENSE-MIT](LICENSE-MIT)) and the Apache License (Version 2.0, [LICENSE-APACHE](LICENSE-APACHE)), at your option (`MIT OR Apache-2.0`).

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in `lean-spv` by you, as defined in the Apache-2.0 license, shall be dual-licensed as above, without any additional terms or conditions.

Vendored third-party upstream specifications under `vendor/` retain their respective upstream licenses (`MIT`, `CC-BY-4.0`, `Apache-2.0`, and `BSD-3-Clause`; see *Upstream Specification Attributions* above and `vendor/*/LICENSE`).
