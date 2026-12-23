import LeanSpv.Verify.ViewLiteral

/-!
# The XOR of the partial sums of a sumcheck round (`LeanSpv.Verify.KeccakGkrReduceBinary`)

`words` is `tests/fixtures/dsig_keccak_gkr_reduce.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.KeccakGkrReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslang -V --target-env vulkan1.2 -I. keccak_gkr_reduce.comp`. -/
def words : Array UInt32 := #[
  119734787, 66816, 524299, 69, 0, 131089, 1, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622, 0, 1, 589839,
  5, 4, 1852399981, 0, 11, 19, 45, 62, 393232, 4, 17, 64, 1, 1, 196611, 2, 460, 262149, 4, 1852399981, 0, 196613, 8,
  105, 524293, 11, 1197436007, 1633841004, 1986939244, 1952539503, 1231974249, 68, 262149, 17, 1752397136, 0,
  262150, 17, 0, 110, 327686, 17, 1, 1735287154, 29541, 196613, 19, 25456, 196613, 30, 120, 196613, 31, 114, 262149,
  43, 1953653072, 7102825, 327686, 43, 0, 1953653104, 7102825, 196613, 45, 0, 196613, 60, 7632207, 327686, 60, 0,
  1601467759, 119, 196613, 62, 0, 262215, 11, 11, 28, 327752, 17, 0, 35, 0, 327752, 17, 1, 35, 4, 196679, 17, 2,
  262215, 42, 6, 4, 262216, 43, 0, 24, 327752, 43, 0, 35, 0, 196679, 43, 2, 262215, 45, 34, 0, 262215, 45, 33, 0,
  262215, 59, 6, 4, 262216, 60, 0, 25, 327752, 60, 0, 35, 0, 196679, 60, 2, 262215, 62, 34, 0, 262215, 62, 33, 1,
  262215, 68, 11, 25, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 262176, 7, 7, 6, 262167, 9, 6, 3, 262176, 10, 1, 9,
  262203, 10, 11, 1, 262187, 6, 12, 0, 262176, 13, 1, 6, 262174, 17, 6, 6, 262176, 18, 9, 17, 262203, 18, 19, 9,
  262165, 20, 32, 1, 262187, 20, 21, 0, 262176, 22, 9, 6, 131092, 25, 262187, 20, 38, 1, 196637, 42, 6, 196638, 43,
  42, 262176, 44, 12, 43, 262203, 44, 45, 12, 262176, 52, 12, 6, 196637, 59, 6, 196638, 60, 59, 262176, 61, 12, 60,
  262203, 61, 62, 12, 262187, 6, 66, 64, 262187, 6, 67, 1, 393260, 9, 68, 66, 67, 67, 327734, 2, 4, 0, 3, 131320, 5,
  262203, 7, 8, 7, 262203, 7, 30, 7, 262203, 7, 31, 7, 327745, 13, 14, 11, 12, 262205, 6, 15, 14, 196670, 8, 15,
  262205, 6, 16, 8, 327745, 22, 23, 19, 21, 262205, 6, 24, 23, 327854, 25, 26, 16, 24, 196855, 28, 0, 262394, 26,
  27, 28, 131320, 27, 65789, 131320, 28, 196670, 30, 12, 196670, 31, 12, 131321, 32, 131320, 32, 262390, 34, 35, 0,
  131321, 36, 131320, 36, 262205, 6, 37, 31, 327745, 22, 39, 19, 38, 262205, 6, 40, 39, 327856, 25, 41, 37, 40,
  262394, 41, 33, 34, 131320, 33, 262205, 6, 46, 31, 327745, 22, 47, 19, 21, 262205, 6, 48, 47, 327812, 6, 49, 46,
  48, 262205, 6, 50, 8, 327808, 6, 51, 49, 50, 393281, 52, 53, 45, 21, 51, 262205, 6, 54, 53, 262205, 6, 55, 30,
  327878, 6, 56, 55, 54, 196670, 30, 56, 131321, 35, 131320, 35, 262205, 6, 57, 31, 327808, 6, 58, 57, 38, 196670,
  31, 58, 131321, 32, 131320, 34, 262205, 6, 63, 8, 262205, 6, 64, 30, 393281, 52, 65, 62, 21, 63, 196670, 65, 64,
  65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 69, body := [.variable 11 .private_ .u32 3, .store 11 70 plain, .ptrChain 72 11 4 [], .store 72 71
    plain, .ptrChain 74 11 8 [], .store 74 73 plain], term := .branch 75 },
  { label := 75, merge := .selectionMerge 86, body := [.variable 76 .function .u32 1, .variable 77 .function .u32 1,
    .variable 78 .function .u32 1, .ptrChain 79 11 0 [], .load 80 79 plain, .store 76 80 plain, .load 81 76 plain,
    .ptrChain 82 19 0 [], .load 83 82 plain, .bin 84 .uGreaterThanEqual 81 83], term := .branchCond 84 85 86 },
  { label := 85, term := .return_ },
  { label := 86, body := [.store 77 12 plain, .store 78 12 plain], term := .branch 87 },
  { label := 87, merge := .loopMerge 107 104, term := .branch 88 },
  { label := 88, body := [.load 89 78 plain, .ptrChain 90 19 4 [], .load 91 90 plain, .bin 92 .uLessThan 89 91],
    term := .branchCond 92 93 107 },
  { label := 93, body := [.load 94 78 plain, .ptrChain 95 19 0 [], .load 96 95 plain, .bin 97 .iMul 94 96, .load 98
    76 plain, .bin 99 .iAdd 97 98, .ptrChain 100 45 0 [⟨99, 4, none, false⟩], .load 101 100 plain, .load 102 77
    plain, .bin 103 .bitwiseXor 102 101, .store 77 103 plain], term := .branch 104 },
  { label := 104, body := [.load 105 78 plain, .bin 106 .iAdd 105 38, .store 78 106 plain], term := .branch 87 },
  { label := 107, body := [.load 108 76 plain, .load 109 77 plain, .ptrChain 110 62 0 [⟨108, 4, none, false⟩],
    .store 110 109 plain], term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(12, .scalar (.u32 0)), (21, .scalar (.u32 0)), (38, .scalar (.u32 1)), (66, .scalar (.u32 64)), (67, .scalar
      (.u32 1)), (68, .comp [.u32 64, .u32 1, .u32 1]), (19, .scalar (.ptr ⟨.pushConstant, 0, 0, .u32⟩)), (45,
      .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (62, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(70, .globalInvocationId, 0), (71, .globalInvocationId, 1), (73, .globalInvocationId, 2)]
  localSize := (64, 1, 1)
  buffers := [(.pushConstant, 0, 0, 0), (.storageBuffer, 0, 0, 0), (.storageBuffer, 1, 0, 1)]

embed_view view words

/-- The view passes every check of the complete validator. -/
theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel

/-- **The program proved correct is the binary**: `words` satisfies every rule of the complete validator, and lifting it
gives `entry`. -/
theorem binary : CompilesTo words entry := compilesTo_view view_eq checked (by decide +kernel)

#leanspv_verify_axioms binary

end LeanSpv.Verify.KeccakGkrReduce
