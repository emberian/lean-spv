# `lean-spv`: Mechanized SPIR-V 1.6, Structured SIMT Reconvergence, `SIMT-Step` Subgroups, and the Vulkan Memory Model in Lean 4

`lean-spv` is a self-contained Lean 4 formalization of the Khronos SPIR-V 1.6 compute intermediate representation and Vulkan execution & memory consistency model, built directly from the authoritative machine-readable specifications:

1. **`LeanSpv.Grammar` & `LeanSpv.Binary`** — Complete SPIR-V 1.6 opcode, capability, decoration, built-in, and operand tables generated mechanically from Khronos's official `spirv.core.grammar.json` + verified binary `.spv` (`Array UInt32`) decoder/encoder with round-trip injectivity theorems (`decodeWords (encodeWords m) = .ok m`), a validator for §2.4 layout, ids, blocks and capabilities (`validate_sound`), the requirements of the Vulkan environment (`validateVulkan_sound`), the complete validator for compute modules (`validateVulkanComplete`, below), and the `leanspv-inspect` command.
2. **`LeanSpv.Cfg`** — Mechanization of SPIR-V §3.11 structured control flow (`OpSelectionMerge`, `OpLoopMerge`, `OpPhi`, dominance & post-dominance), porting Klimis, Wickerson & Donaldson (*"Taking Back Control in an Intermediate Representation for GPU Computing"*, POPL 2023, `vendor/imperial-popl23/StructuredDominanceCFG.als`). `StructurallyValid` states the rules over paths. `checkStructuredCfgFast` decides it for every graph (`checkStructuredCfgFast_iff`), with sets of blocks held in single numbers, which the Lean kernel computes with quickly.
3. **`LeanSpv.Simt`** — Multi-wave / Wave32 operational semantics with Dynamic Basic Blocks, non-uniform subgroup collectives (`OpGroupNonUniform*` shuffles, ballots, reductions, scans), byte-granular memory (8- to 64-bit members, vectors and structures in one buffer, `PhysicalStorageBuffer64` addresses), function calls, read-only buffers such as push constants, and explicit SPIR-V undefined-behavior detection (among it control barriers that some invocations do not reach), porting Chen, Rehman, Martínez & Sorensen (*"SIMT-Step Execution: A Flexible Operational Semantics for GPU Subgroup Behavior"*, PLDI 2026, `vendor/simt-step-pldi26/`).
4. **`LeanSpv.Memory`** — Mechanization of the official Khronos Vulkan + SPIR-V scoped weak memory consistency model (`vendor/khronos/spirv.als`, CC-BY 4.0, and `vendor/dat3m/vulkan*.cat`, MIT), including storage-class semantics, hierarchical scopes (`Invocation`, `Subgroup`, `Workgroup`, `QueueFamily`, `Device`), availability/visibility domain chains, control-barrier dynamic instances, data-race freedom (DRF) confluence theorems, and executable litmus verification.

5. **`LeanSpv.Lift`** — Types, decorations and std430 layouts of binary modules, SSA dominance, structured control flow and typing (`checkSsaAndCfg_sound`), and a lifter from `GLCompute` entry points to `Simt` programs with an executor that is proved to follow the semantics (`run_sound`). The tests run lifted production shaders (a Reed-Solomon coder and a BLAKE3 lattice hash) and compare every output byte with independent implementations.
6. **`LeanSpv.Vulkan`** — Whole dispatches: every subgroup runs under a SIMT-Step policy, and the union of their events with the host's is a consistent execution of the memory model. Kernels that conflict only across barrier epochs are race-free and deterministic (`epoch_disjoint_dispatch_raceFree_and_deterministic`). `AllReduce` proves a compiled shader that sums across subgroups correct in all executions (`allReduce_correct`); `Teeth` shows the races that appear without the right barrier.

7. **`LeanSpv.Verify`** — Theorems about `.spv` files. `compile` decodes the words of a binary, runs the complete validator on them and lifts them, all inside the Lean kernel, so the program a theorem runs is known to be the binary's. `kernel_sound` reduces the safety of a whole dispatch to conditions on one invocation at a time: its run finishes, it meets the other lanes at the same collectives and barriers, and it writes only words it owns in the current barrier epoch. Then, under every subgroup model, no execution is undefined, no consistent execution has a data race, and reads return the last write of an earlier epoch. `VerifiedKernels` applies this to the shaders below, and in every execution the host reads the specified values. `Segments` cuts long runs into pieces that are evaluated once for all lanes and all values. `embed_view` writes the parsed form of a binary down as a definition that the kernel checks against the words, so that each part of the validation has a proof of its own. `KernelTeeth` and `FissionScanTeeth` show data races in shaders compiled without their barrier or with a barrier that lacks `WorkgroupMemory` semantics, and undefined behaviour in shaders that use a barrier or a shuffle in divergent control flow.

- **`LeanSpv.Emit`** — A module builder that writes SPIR-V 1.5 and 1.6 binaries without a GLSL front end. Every module it returns decodes back to itself and numbers its results `1 … bound - 1`, each once (`buildRawModule_decodeBytes`, `buildRawModule_ids_unique_and_bounded`). `emitSimtProg` writes a `Simt` program as a compute shader.
- **`LeanSpv.Sbpf`** — A compiler from flat sBPF programs, with arbitrary jumps, calls and byte-addressed memory, to 32-lane Vulkan compute shaders, proved down to the bytes of the `.spv` file.
  - *Machine.* `FlatSbpfProg` has loads and stores of 1, 2, 4 and 8 bytes, little endian (`load_bytes`, `store_bytes`), in one memory window, and calls that keep `r6` to `r10` in a frame and move `r10`. An access has to lie within one aligned 8-byte word: other unaligned accesses, which Solana's VM allows, fault here with `accessViolation`. A call beyond `maxCalls` open ones faults. There are no syscalls and no ELF loader, and targets are instruction indices.
  - *Calls.* `inline` gives each call that can be reached its own copy of the program, down to `maxCalls` open calls, and puts the saved registers behind the window. A call and an exit still cost one unit each. The program without calls ends exactly as the one with calls does (`inline_refines`).
  - *Structurizer.* `structurize` turns any program with jumps into structured control flow. It recognizes conditionals and loops, which need no dispatch, and runs the rest (loops with several entries, crossing jumps) as cases of a dispatch loop. The structured program ends as the one with jumps does: same status, and unless the lane ran out of compute units the same registers, memory and remaining units (`structurize_refines`). Its shader has at most `1740 * n + 2000` ids for `n` instructions (`structurizeSbpf_ids`).
  - *Compiler.* For all inputs and every SIMT-Step policy, the compiled `Simt` program is in SSA form, has no undefined behaviour and no data race, and leaves in each lane's record the final state of the sBPF machine (`compileSbpf_ssa`, `compileSbpf_safe_all_policies`, `compileSbpf_raceFree`, `compileSbpf_refines_sbpf`).
  - *Binary.* The compiler reads its own output back and returns bytes only if a proved checker finds that they decode, pass the complete validator, and lift to the compiled program up to names (`emitSimtBytes_sound`, `welded_finishes`, `welded_ends`). `compileFlatSbpfBytes_vulkan_refines_flat` (and `compileSbpfBytes_vulkan_refines_sbpf` for structured programs) is the result for these bytes: in every dispatch, for any number of workgroups, any subgroup size, every SIMT-Step policy and every execution that is consistent in the Vulkan memory model, there is no undefined behaviour and no data race, and the host reads from each record the final state of the sBPF machine.
  - *Size.* The compiler takes a program if its copies have at most 2^20 instructions together and its memory at most 2^26 words (`FlatSbpfProg.Fits`), and answers `tooLarge` otherwise. Without calls there is one copy, so the length of the program and of its window decide (`fits_of_bounds`). Everything that has to fit into 32 bits then does (`structured_runnable`).
  - *Not proved:* that the check accepts every compiled program, and with it that every output of the structurizer obeys the structured control-flow rules. If the check refuses, there are no bytes. Not every program that fits can be accepted: SPIR-V allows 4,194,303 ids in a module, and one instruction can take 34 (`be64`), so a program of some hundred thousand instructions may be refused with `tooManyIds`. The check accepted all programs in `tests/test_emit_sbpf.py`, among them hundreds of random ones that are only compiled; the test also runs the shaders on Vulkan drivers.

Zero `sorry`, zero custom `axiom`s, zero `bv_decide`, and zero `native_decide` across all proof modules (`python3 scripts/check_no_sins.py`).

## The complete validator

`validateVulkanComplete : RawModule → Except ValidationError ValidatedVulkanModule` (`LeanSpv/Binary/ValidateComplete.lean`; `leanspv-inspect --vulkan-full`) checks a Vulkan compute module. `validateVulkanComplete_sound` states what acceptance means, in terms that do not mention the checker (`ValidVulkanComplete`):

- the §2.4 layout, id bounds and uniqueness, capabilities, addressing and memory model, and workgroup size;
- structured control flow by the rules of the POPL 2023 model, with every `OpPhi` listing exactly the predecessors of its block;
- the definition of every operand dominates its use, and each value of an `OpPhi` is available at the end of its parent;
- the type of every instruction, with storage classes, access chains, scopes and memory semantics (`TypeRules.lean`: `ruleOf` gives each opcode its rule, `Rule.Holds` says what it asks);
- declarations at module level, block decorations and offsets, descriptors, built-in inputs, the variables an entry point lists, and no recursion.

An instruction without a typing rule (images, matrices, ray queries, cooperative matrices) is refused. The alignment and overlap of block members and the limits of a device are not checked. The control-flow check does about one operation per block and edge, times the depth of nesting, on sets of blocks: `--vulkan-full` takes 10 seconds of CPU for a shader with a function of 6,127 blocks, and 3 for one with a function of 11,917. In the Lean kernel, the control-flow check of 134 blocks takes 5 seconds and that of 333 takes 17. `ValidateTeeth.lean` proves about eight malformed binaries that `validateVulkan` accepts them and this validator does not.

Scopes and memory semantics that the memory model has no meaning for are refused: without this a binary could pass and have no consistent execution at all, and theorems about its executions would say nothing. `atomic_semantics_ok` and `barrier_semantics_ok` (`LeanSpv/Lift/SemanticsOk.lean`) prove that the accepted ones are well-formed. In two places this is stricter than `spirv-val`: atomics and barriers may not have memory scope `Invocation`, and the lane operand of a shuffle has to be a 32-bit integer.

## Verified kernels

Each theorem of `LeanSpv/Verify/VerifiedKernels.lean` speaks about the words of a `.spv` file: they pass the complete validator, no execution is undefined under any subgroup model, no execution that the Vulkan memory model allows has a data race, and the host reads the specified result, for all inputs. In the first table, workgroup and subgroup sizes are fixed.

Such executions exist. `subgroupReduce_inhabited` and its siblings prove it for all inputs and every subgroup model, from a general theorem: `Certified.inhabited` (`LeanSpv/Verify/Inhabited.lean`) runs any dispatch that `kernel_sound` covers, with all lanes in lockstep, and turns the run into a consistent execution. The program may not have calls, and no invocation may come to an atomic, an access to a whole composite, an `OpMemoryBarrier` or a subgroup-scope control barrier. `compileFlatSbpfBytes_inhabited` is the same for compiled sBPF.

| theorem | shader | result |
|---|---|---|
| `subgroupReduce_verified` | 2 waves of 32, `subgroupAdd` and shared memory | the sum of 64 words |
| `lthashReduce_verified` | 4 waves of 32 | the sum of four partial LtHashes, as 16-bit integers |
| `fissionScan_verified` | 4 waves of 32, exclusive scan, shared totals, barrier, reduction | the saturating fee accumulator each of 128 transactions starts from; the same as in-order processing if the sum fits 32 bits |
| `gf2_64Butterfly_verified` | 32 lanes, 4-bit carry-less multiplication in a loop | butterflies of the additive FFT over GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) |
| `blake3Compress_verified` | 32 lanes, 7 rounds; 134 blocks, since the round macros are `do … while (false)` loops | the BLAKE3 compression function |

The shaders are in `tests/shaders`. The arithmetic of the butterflies and of BLAKE3 is copied from production shaders, and the shaders around it are written for these proofs. `scripts/embed_kernel.py` writes the Lean file for a binary.

### Shipped shaders

These binaries are what the build of a production prover, `dsig-vulkan` (binary-field commitments, sumchecks and Merkle trees), makes of its shaders, unchanged. The first three are verified as above, for any subgroup size and any contents of the buffers.

| theorem | shader | result |
|---|---|---|
| `keccakGkrLut192_verified` | `keccak_gkr_lut.comp`, 768 workgroups of 64, as the prover dispatches it | the byte tables of a GKR layer over GF(2^192): entry `(d, v)` is the sum of the coefficients `8 d + t` over the bits `t` set in `v` |
| `keccakGkrLut320_verified` | the same for GF(2^320), 1280 workgroups | the same |
| `keccakGkrReduce_verified` | `keccak_gkr_reduce.comp`, any number of workgroups | the XOR of `ranges` rows of `n` words, for all push constants `n` and `ranges` |

They have the shape that `WordMap` (`LeanSpv/Verify/WordMap.lean`) covers: invocation `i` reads inputs and push constants and stores at most word `i` of the output. What remains to be shown is the run of one invocation, whatever it loads, in the logic of `LaneWp`. `WordMap.verified` and `WordMap.inhabited` give safety, race freedom, the result and the existence of executions for every size of dispatch.

Reading the other shaders of that prover turned up a data race: `turboshake_pow_grind.comp` and `wiring_entries.comp` poll a word with a plain load while other workgroups update it atomically. The `poll_*` litmus tests (`LeanSpv/Memory/Litmus/Compute.lean`) prove that the pattern races, `coherent` or not, and that an atomic load does not.

Six larger binaries are proved valid, by `valid` in a file of their own: they satisfy every rule of the complete validator. What they compute is not proved.

| file in `LeanSpv/Verify` | shader | words | blocks |
|---|---|---|---|
| `BinPcsSumcheckShader` | sumcheck rounds over GF(2^192) | 28,663 | 493 |
| `KeccakGkrGridShader` | sums of a GKR round | 5,565 | 130 |
| `BinPcsMobiusShader` | Möbius transform and changes of layout | 3,007 | 88 |
| `BinMerkleLeafShader` | Merkle leaves, Keccak-256 | 5,303 | 159 |
| `BinMerkleNodeShader` | Merkle nodes, Keccak-256 | 5,475 | 176 |
| `LtHashShader` | BLAKE3 lattice hash of a validator | 38,215 | 662 |

The tests run the lifted Merkle, Möbius and GKR shaders and compare the results with independent implementations. For the LtHash shader, lifting inlines 8,561 blocks, and evaluating that in the kernel takes more than 36 GB.

## Building and testing

```
lake build && lake exe leanspv-inspect tests/fixtures/tr_naive.spv
python3 scripts/gen_spirv_grammar.py --check   # generated tables match the vendored JSON
python3 tests/run_tests.py                     # fixtures, rule cases, grammar tables, malformed modules
python3 tests/test_emit_sbpf.py                 # builder, structurizer and sBPF compiler; uses spirv-val and Vulkan if present
python3 tests/fuzz_against_spirv_val.py --exe .lake/build/bin/leanspv-inspect tests/fixtures/tr_naive.spv
```

The last one needs `spirv-val`; `--vulkan` and `--vulkan-full` compare these flags of `leanspv-inspect` with the Vulkan environment.
`leanspv-inspect` alone runs `validate`, which leaves types and dominance to `--vulkan-full`.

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
