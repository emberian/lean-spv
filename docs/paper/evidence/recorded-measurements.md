# Recorded measurements

These runs were made while the library was developed, before the paper. `verify_paper_claims.py` compares the paper with
this record. It does not repeat them.

| What | Commit | Result |
|---|---|---|
| Compiled sBPF shaders on an AMD Radeon RX 6750 XT with RADV, and on llvmpipe; loops with two entries included | `62912f2` | 39 of 39 shaders give exactly the predicted buffer on both |
| `checkStructuredCfg` against `spirv-val` v2026.4 on random and mutated control-flow graphs, two seeds of 5,000 | `b66aca8` | 9,984 of 10,000 verdicts agree. In 14 of the 16 others `spirv-val` also constrains structurally unreachable blocks; in 2 the checker is stricter |
| `checkVulkanExec` against the verdicts of the Khronos Alloy tests, 90 files | `186aaae` | 173 of 173 verdicts agree |
| `validateVulkanComplete` on 210 modules (production shaders with and without optimization, and fixtures), 8 s each on a busy machine | `f0aab71` | 188 accepted; 17 not finished, all with many blocks; 4 refused for cooperative matrices; 1 refused by `spirv-val` as well |

The first version of the SSA check used structural dominance, and refused valid modules in which a value defined in a loop
body is used after the loop. Comparison with `spirv-val` found this. The check now uses ordinary dominance.

With the usual `do { … } while (false)` around the round macros, the BLAKE3 kernel has 135 blocks, and the control-flow check is
too slow to be evaluated in the Lean kernel.
