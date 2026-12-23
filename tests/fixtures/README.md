# Fixtures

Compute shaders, most of them from two production Vulkan projects by the same author, compiled with
`glslangValidator -V --target-env vulkan1.3 -S comp` (no optimizer):

| module | source | flags |
|---|---|---|
| `tr_naive`, `tr_masked` | trjitt `gpu/shaders/sbpf_simt_{naive,masked}.comp` | |
| `tr_replay` | trjitt `gpu/elf_megakernel/replay.comp` | `-DMASKED=0` |
| `all_reduce` | `tests/shaders/all_reduce.comp` in this repository | |
| `subgroup_reduce`, `lthash_reduce` | `tests/shaders/`, by `glslc -O --target-env=vulkan1.3` | |
| `fission_scan`, `gf2_64_butterfly`, `blake3_compress` | `tests/shaders/`, by `glslc -O --target-env=vulkan1.3`; the arithmetic of the last two is copied from production shaders, the BLAKE3 macros verbatim | |
| `divergent_barrier`, `inactive_shuffle` | same; wrong on purpose, though valid | |
| `missing_barrier` | `tests/shaders/subgroup_reduce.comp`, by `glslc`; wrong on purpose | `-DLANES=8 -DNO_BARRIER` |
| `fission_no_barrier`, `fission_buffer_barrier` | `tests/shaders/fission_scan.comp`, by `glslc -O`; wrong on purpose | `-DWAVES=2u -DWAVE=1u` with `-DNO_BARRIER` or `-DBUFFER_BARRIER` |
| `mixed_widths` | `tests/shaders/mixed_widths.spvasm`, by `spirv-as --target-env spv1.5` | |
| `emb_blake3_lthash` | emberdancer `src/ballet/gpu/blake3_lthash.comp`, proved valid (`LeanSpv/Verify/LtHashShader.lean`) | |
| `emb_reedsol_turbine` | emberdancer `src/ballet/gpu/reedsol_turbine.comp` | |
| `emb_reedsol_turbine_g` | same | `-g` |
| `emb_reedsol_turbine_gVS` | same | `-gVS` |

`emb_reedsol_turbine_gVS.spv` is invalid, and is here for that reason: with `-gVS` this glslang puts
`OpPhi` after a debug instruction, which both `spirv-val` and `leanspv-inspect` refuse.

`expected.json` is the SPIRV-Tools view of these files:
`cd tests/fixtures && python3 ../spirv_oracle.py *.spv > expected.json`.
