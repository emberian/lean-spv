import LeanSpv.Verify.ViewLiteral

/-!
# The binary of a scan whose barrier orders buffer memory only (`LeanSpv.Verify.FissionBufferBarrierBinary`)

`words` is `tests/fixtures/fission_buffer_barrier.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.FissionBufferBarrier

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute -DWAVES=2u -DWAVE=1u -DBUFFER_BARRIER fission_scan.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 86, 0, 131089, 1, 131089, 61, 131089, 63, 393227, 1, 1280527431, 1685353262, 808793134,
  0, 196622, 0, 1, 720911, 5, 4, 1852399981, 0, 10, 13, 16, 22, 42, 68, 393232, 4, 17, 2, 1, 1, 262215, 10, 11, 29,
  196679, 13, 0, 262215, 13, 11, 41, 196679, 14, 0, 262215, 16, 11, 40, 262215, 19, 6, 4, 196679, 20, 2, 262216, 20,
  0, 24, 327752, 20, 0, 35, 0, 262216, 20, 1, 24, 327752, 20, 1, 35, 4, 262216, 20, 2, 24, 327752, 20, 2, 35, 8,
  196679, 22, 24, 262215, 22, 33, 0, 262215, 22, 34, 0, 262215, 65, 6, 4, 196679, 66, 2, 262216, 66, 0, 25, 327752,
  66, 0, 35, 0, 196679, 68, 25, 262215, 68, 33, 1, 262215, 68, 34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0,
  262176, 9, 1, 6, 262203, 9, 10, 1, 262203, 9, 13, 1, 262203, 9, 16, 1, 196637, 19, 6, 327710, 20, 6, 6, 19,
  262176, 21, 12, 20, 262203, 21, 22, 12, 262165, 23, 32, 1, 262187, 23, 24, 2, 262176, 26, 12, 6, 262187, 6, 31, 3,
  262187, 6, 34, 0, 131092, 35, 262187, 6, 39, 2, 262172, 40, 6, 39, 262176, 41, 4, 40, 262203, 41, 42, 4, 262176,
  47, 4, 6, 262187, 6, 51, 72, 196637, 65, 6, 196638, 66, 65, 262176, 67, 12, 66, 262203, 67, 68, 12, 262187, 23,
  69, 0, 262187, 23, 77, 1, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 11, 10, 262205, 6, 14, 13, 262205, 6, 17, 16,
  393281, 26, 27, 22, 24, 11, 262205, 6, 28, 27, 393565, 6, 32, 31, 2, 28, 327850, 35, 36, 14, 34, 196855, 38, 0,
  262394, 36, 37, 38, 131320, 37, 327808, 6, 46, 32, 28, 327745, 47, 48, 42, 17, 196670, 48, 46, 131321, 38, 131320,
  38, 262368, 39, 39, 51, 327856, 35, 55, 14, 17, 196855, 58, 0, 262394, 55, 57, 62, 131320, 57, 327745, 47, 60, 42,
  14, 262205, 6, 61, 60, 131321, 58, 131320, 62, 131321, 58, 131320, 58, 458997, 6, 85, 61, 57, 34, 62, 393565, 6,
  64, 31, 0, 85, 327745, 26, 71, 22, 69, 262205, 6, 72, 71, 327808, 6, 74, 72, 64, 327808, 6, 76, 74, 32, 327745,
  26, 78, 22, 77, 262205, 6, 79, 78, 458764, 6, 80, 1, 38, 76, 79, 393281, 26, 81, 68, 69, 11, 196670, 81, 80,
  65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 86, body := [.variable 10 .private_ .u32 1, .store 10 87 plain, .variable 13 .private_ .u32 1, .store
    13 88 plain, .variable 16 .private_ .u32 1, .store 16 89 plain], term := .branch 90 },
  { label := 90, merge := .selectionMerge 101, body := [.load 91 10 plain, .load 92 13 plain, .load 93 16 plain,
    .ptrChain 94 22 8 [⟨91, 4, none, false⟩], .load 95 94 plain, .group 96 (.arith .iAdd .exclusiveScan 0) [95],
    .bin 97 .iEqual 92 34], term := .branchCond 97 98 101 },
  { label := 98, body := [.bin 99 .iAdd 96 95, .ptrChain 100 42 0 [⟨93, 4, some 2, false⟩], .store 100 99 ldsW],
    term := .branch 101 },
  { label := 101, merge := .selectionMerge 107, body := [.controlBarrier .workgroup .workgroup ⟨72⟩, .bin 102
    .uLessThan 92 93], term := .branchCond 102 103 106 },
  { label := 103, body := [.ptrChain 104 42 0 [⟨92, 4, some 2, false⟩], .load 105 104 ldsR], term := .branch 107 },
  { label := 106, term := .branch 107 },
  { label := 107, phis := [⟨108, [(105, 103), (34, 106)]⟩], body := [.group 109 (.arith .iAdd .reduce 0) [108],
    .ptrChain 110 22 0 [], .load 111 110 plain, .bin 112 .iAdd 111 109, .bin 113 .iAdd 112 96, .ptrChain 114 22 4
    [], .load 115 114 plain, .bin 116 .uMin 113 115, .ptrChain 117 68 0 [⟨91, 4, none, false⟩], .store 117 116
    plain], term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(24, .scalar (.u32 2)), (31, .scalar (.u32 3)), (34, .scalar (.u32 0)), (39, .scalar (.u32 2)), (51, .scalar
      (.u32 72)), (69, .scalar (.u32 0)), (77, .scalar (.u32 1)), (22, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)),
      (42, .scalar (.ptr ⟨.workgroup, 42, 0, .u32⟩)), (68, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(87, .localInvocationIndex, 0), (88, .subgroupLocalInvocationId, 0), (89, .subgroupId, 0)]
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

end LeanSpv.Verify.FissionBufferBarrier
