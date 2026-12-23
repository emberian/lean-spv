# Recorded measurements

`verify_paper_claims.py` compares the paper with this record. It does not repeat the measurements. The first four were made
with the code of the commit the paper refers to; the others while the library was developed.

| What | Commit | Result |
|---|---|---|
| Decoding, validating and lifting the BLAKE3 binary in the Lean kernel | `57e0bb4` | 46 s of CPU, 3.3 GB |
| Decoding and validating the LtHash binary in the Lean kernel | `57e0bb4` | 163 s of CPU, 9.6 GB |
| `validateVulkanComplete` on every module that the build of dsig-vulkan makes (its shaders at `3ca19d9d6`) | `57e0bb4` | 103 modules: 102 accepted, 1 refused (cooperative matrices); 1.4 s of CPU |
| `tests/fuzz_against_spirv_val.py`, three seeds of 2,500 | `57e0bb4` | in `fuzz.log` |
| Compiled sBPF shaders on an AMD Radeon RX 6750 XT with RADV and with AMD's open-source driver, and on llvmpipe | `05fa8a6` | in `emit.log`; the compiler and the emitter have not changed since |
| `validateVulkanComplete` on 168 modules compiled from production shaders and 19 fixtures | `bdd78f2` | 187 modules: 182 accepted, 5 refused (4 use cooperative matrices, 1 is a deliberately invalid fixture), none unfinished; 26 s of CPU in all |
| Decoding, validating and lifting the BLAKE3 binary in the Lean kernel, in one evaluation | `05fa8a6` | 104 s, 16 GB |
| `StructurallyValid`, by the earlier checker, against `spirv-val` v2026.4 on random and mutated control-flow graphs, two seeds of 5,000 | `b66aca8` | 9,984 of 10,000 verdicts agree. In 14 of the 16 others `spirv-val` also constrains structurally unreachable blocks; in 2 the checker is stricter |
| `checkVulkanExec` against the verdicts of the Khronos Alloy tests, 90 files | `186aaae` | 173 of 173 verdicts agree |
| `validateVulkanComplete` with the earlier, cubic control-flow check, on 210 modules, 8 s each on a busy machine | `f0aab71` | 188 accepted; 17 not finished, all with many blocks; 4 refused for cooperative matrices; 1 refused by `spirv-val` as well |

The first version of the SSA check used structural dominance, and refused valid modules in which a value defined in a loop
body is used after the loop. Comparison with `spirv-val` found this. The check now uses ordinary dominance.
