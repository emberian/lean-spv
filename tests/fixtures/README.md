# Fixtures

Compute shaders, most of them from three production Vulkan projects by the same author. Unless the table says otherwise they are compiled with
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
| `dsig_*` | dregg-winter-workshop `dsig-v2/crates/dsig-vulkan/shaders/` at `3ca19d9d6`, by glslang 14.3.0 with `-V --target-env vulkan1.2 -I.` as the crate's `build.rs` has it | |
| `dsig_keccak_gkr_lut`, `dsig_keccak_gkr_reduce` | `keccak_gkr_{lut,reduce}.comp`, proved correct (`LeanSpv/Verify/VerifiedKernels.lean`) | |
| `dsig_keccak_gkr_lut_192` | `keccak_gkr_lut.comp`, proved correct | `-DBX_LIMBS=3` |
| `dsig_keccak_gkr_grid_192`, `dsig_binpcs_sumcheck_192`, `dsig_binpcs_mobius_192` | `keccak_gkr_grid.comp`, `binpcs_{sumcheck,mobius}.comp`, proved valid | `-DBX_LIMBS=3` |
| `dsig_bin_merkle_leaf_keccak`, `dsig_bin_merkle_node_keccak` | `bin_merkle_{leaf,node}.comp`, proved valid | `-DTREE_KECCAK=1` |
| `emb_reedsol_turbine` | emberdancer `src/ballet/gpu/reedsol_turbine.comp` | |
| `emb_reedsol_turbine_g` | same | `-g` |
| `emb_reedsol_turbine_gVS` | same | `-gVS` |

`emb_reedsol_turbine_gVS.spv` is invalid, and is here for that reason: with `-gVS` this glslang puts
`OpPhi` after a debug instruction, which both `spirv-val` and `leanspv-inspect` refuse.

`expected.json` is the SPIRV-Tools view of these files:
`cd tests/fixtures && python3 ../spirv_oracle.py *.spv > expected.json`.
