import LeanSpv.Verify.ViewLiteral

/-!
# The binary of a scan without its barrier (`LeanSpv.Verify.FissionNoBarrierBinary`)

`words` is `tests/fixtures/fission_no_barrier.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.FissionNoBarrier

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute -DWAVES=2u -DWAVE=1u -DNO_BARRIER fission_scan.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 83, 0, 131089, 1, 131089, 61, 131089, 63, 393227, 1, 1280527431, 1685353262, 808793134,
  0, 196622, 0, 1, 720911, 5, 4, 1852399981, 0, 10, 13, 16, 22, 42, 65, 393232, 4, 17, 2, 1, 1, 262215, 10, 11, 29,
  196679, 13, 0, 262215, 13, 11, 41, 196679, 14, 0, 262215, 16, 11, 40, 262215, 19, 6, 4, 196679, 20, 2, 262216, 20,
  0, 24, 327752, 20, 0, 35, 0, 262216, 20, 1, 24, 327752, 20, 1, 35, 4, 262216, 20, 2, 24, 327752, 20, 2, 35, 8,
  196679, 22, 24, 262215, 22, 33, 0, 262215, 22, 34, 0, 262215, 62, 6, 4, 196679, 63, 2, 262216, 63, 0, 25, 327752,
  63, 0, 35, 0, 196679, 65, 25, 262215, 65, 33, 1, 262215, 65, 34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0,
  262176, 9, 1, 6, 262203, 9, 10, 1, 262203, 9, 13, 1, 262203, 9, 16, 1, 196637, 19, 6, 327710, 20, 6, 6, 19,
  262176, 21, 12, 20, 262203, 21, 22, 12, 262165, 23, 32, 1, 262187, 23, 24, 2, 262176, 26, 12, 6, 262187, 6, 31, 3,
  262187, 6, 34, 0, 131092, 35, 262187, 6, 39, 2, 262172, 40, 6, 39, 262176, 41, 4, 40, 262203, 41, 42, 4, 262176,
  47, 4, 6, 196637, 62, 6, 196638, 63, 62, 262176, 64, 12, 63, 262203, 64, 65, 12, 262187, 23, 66, 0, 262187, 23,
  74, 1, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 11, 10, 262205, 6, 14, 13, 262205, 6, 17, 16, 393281, 26, 27, 22,
  24, 11, 262205, 6, 28, 27, 393565, 6, 32, 31, 2, 28, 327850, 35, 36, 14, 34, 196855, 38, 0, 262394, 36, 37, 38,
  131320, 37, 327808, 6, 46, 32, 28, 327745, 47, 48, 42, 17, 196670, 48, 46, 131321, 38, 131320, 38, 327856, 35, 52,
  14, 17, 196855, 55, 0, 262394, 52, 54, 59, 131320, 54, 327745, 47, 57, 42, 14, 262205, 6, 58, 57, 131321, 55,
  131320, 59, 131321, 55, 131320, 55, 458997, 6, 82, 58, 54, 34, 59, 393565, 6, 61, 31, 0, 82, 327745, 26, 68, 22,
  66, 262205, 6, 69, 68, 327808, 6, 71, 69, 61, 327808, 6, 73, 71, 32, 327745, 26, 75, 22, 74, 262205, 6, 76, 75,
  458764, 6, 77, 1, 38, 73, 76, 393281, 26, 78, 65, 66, 11, 196670, 78, 77, 65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 83, body := [.variable 10 .private_ .u32 1, .store 10 84 plain, .variable 13 .private_ .u32 1, .store
    13 85 plain, .variable 16 .private_ .u32 1, .store 16 86 plain], term := .branch 87 },
  { label := 87, merge := .selectionMerge 98, body := [.load 88 10 plain, .load 89 13 plain, .load 90 16 plain,
    .ptrChain 91 22 8 [⟨88, 4, none, false⟩], .load 92 91 plain, .group 93 (.arith .iAdd .exclusiveScan 0) [92],
    .bin 94 .iEqual 89 34], term := .branchCond 94 95 98 },
  { label := 95, body := [.bin 96 .iAdd 93 92, .ptrChain 97 42 0 [⟨90, 4, some 2, false⟩], .store 97 96 ldsW],
    term := .branch 98 },
  { label := 98, merge := .selectionMerge 104, body := [.bin 99 .uLessThan 89 90], term := .branchCond 99 100 103 },
  { label := 100, body := [.ptrChain 101 42 0 [⟨89, 4, some 2, false⟩], .load 102 101 ldsR], term := .branch 104 },
  { label := 103, term := .branch 104 },
  { label := 104, phis := [⟨105, [(102, 100), (34, 103)]⟩], body := [.group 106 (.arith .iAdd .reduce 0) [105],
    .ptrChain 107 22 0 [], .load 108 107 plain, .bin 109 .iAdd 108 106, .bin 110 .iAdd 109 93, .ptrChain 111 22 4
    [], .load 112 111 plain, .bin 113 .uMin 110 112, .ptrChain 114 65 0 [⟨88, 4, none, false⟩], .store 114 113
    plain], term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(24, .scalar (.u32 2)), (31, .scalar (.u32 3)), (34, .scalar (.u32 0)), (39, .scalar (.u32 2)), (66, .scalar
      (.u32 0)), (74, .scalar (.u32 1)), (22, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (42, .scalar (.ptr
      ⟨.workgroup, 42, 0, .u32⟩)), (65, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(84, .localInvocationIndex, 0), (85, .subgroupLocalInvocationId, 0), (86, .subgroupId, 0)]
  localSize := (2, 1, 1)
  buffers := [(.storageBuffer, 0, 0, 0), (.workgroup, 42, 0, 42), (.storageBuffer, 1, 0, 1)]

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

end LeanSpv.Verify.FissionNoBarrier
