import LeanSpv.Verify.ViewLiteral

/-!
# The binary of the fee-accumulator scan (`LeanSpv.Verify.FissionScanBinary`)

`words` is `tests/fixtures/fission_scan.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.FissionScan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute fission_scan.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 87, 0, 131089, 1, 131089, 61, 131089, 63, 393227, 1, 1280527431, 1685353262, 808793134,
  0, 196622, 0, 1, 720911, 5, 4, 1852399981, 0, 10, 13, 16, 22, 42, 68, 393232, 4, 17, 128, 1, 1, 262215, 10, 11,
  29, 196679, 13, 0, 262215, 13, 11, 41, 196679, 14, 0, 262215, 16, 11, 40, 262215, 19, 6, 4, 196679, 20, 2, 262216,
  20, 0, 24, 327752, 20, 0, 35, 0, 262216, 20, 1, 24, 327752, 20, 1, 35, 4, 262216, 20, 2, 24, 327752, 20, 2, 35, 8,
  196679, 22, 24, 262215, 22, 33, 0, 262215, 22, 34, 0, 262215, 65, 6, 4, 196679, 66, 2, 262216, 66, 0, 25, 327752,
  66, 0, 35, 0, 196679, 68, 25, 262215, 68, 33, 1, 262215, 68, 34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0,
  262176, 9, 1, 6, 262203, 9, 10, 1, 262203, 9, 13, 1, 262203, 9, 16, 1, 196637, 19, 6, 327710, 20, 6, 6, 19,
  262176, 21, 12, 20, 262203, 21, 22, 12, 262165, 23, 32, 1, 262187, 23, 24, 2, 262176, 26, 12, 6, 262187, 6, 31, 3,
  262187, 6, 34, 31, 131092, 35, 262187, 6, 39, 4, 262172, 40, 6, 39, 262176, 41, 4, 40, 262203, 41, 42, 4, 262176,
  47, 4, 6, 262187, 6, 49, 2, 262187, 6, 50, 264, 262187, 6, 62, 0, 196637, 65, 6, 196638, 66, 65, 262176, 67, 12,
  66, 262203, 67, 68, 12, 262187, 23, 69, 0, 262187, 23, 77, 1, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 11, 10,
  262205, 6, 14, 13, 262205, 6, 17, 16, 393281, 26, 27, 22, 24, 11, 262205, 6, 28, 27, 393565, 6, 32, 31, 2, 28,
  327850, 35, 36, 14, 34, 196855, 38, 0, 262394, 36, 37, 38, 131320, 37, 327808, 6, 46, 32, 28, 327745, 47, 48, 42,
  17, 196670, 48, 46, 131321, 38, 131320, 38, 262368, 49, 49, 50, 327856, 35, 54, 14, 17, 196855, 57, 0, 262394, 54,
  56, 61, 131320, 56, 327745, 47, 59, 42, 14, 262205, 6, 60, 59, 131321, 57, 131320, 61, 131321, 57, 131320, 57,
  458997, 6, 86, 60, 56, 62, 61, 393565, 6, 64, 31, 0, 86, 327745, 26, 71, 22, 69, 262205, 6, 72, 71, 327808, 6, 74,
  72, 64, 327808, 6, 76, 74, 32, 327745, 26, 78, 22, 77, 262205, 6, 79, 78, 458764, 6, 80, 1, 38, 76, 79, 393281,
  26, 81, 68, 69, 11, 196670, 81, 80, 65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 87, body := [.variable 10 .private_ .u32 1, .store 10 88 plain, .variable 13 .private_ .u32 1, .store
    13 89 plain, .variable 16 .private_ .u32 1, .store 16 90 plain], term := .branch 91 },
  { label := 91, merge := .selectionMerge 102, body := [.load 92 10 plain, .load 93 13 plain, .load 94 16 plain,
    .ptrChain 95 22 8 [⟨92, 4, none, false⟩], .load 96 95 plain, .group 97 (.arith .iAdd .exclusiveScan 0) [96],
    .bin 98 .iEqual 93 34], term := .branchCond 98 99 102 },
  { label := 99, body := [.bin 100 .iAdd 97 96, .ptrChain 101 42 0 [⟨94, 4, some 4, false⟩], .store 101 100 ldsW],
    term := .branch 102 },
  { label := 102, merge := .selectionMerge 108, body := [.controlBarrier .workgroup .workgroup ⟨264⟩, .bin 103
    .uLessThan 93 94], term := .branchCond 103 104 107 },
  { label := 104, body := [.ptrChain 105 42 0 [⟨93, 4, some 4, false⟩], .load 106 105 ldsR], term := .branch 108 },
  { label := 107, term := .branch 108 },
  { label := 108, phis := [⟨109, [(106, 104), (62, 107)]⟩], body := [.group 110 (.arith .iAdd .reduce 0) [109],
    .ptrChain 111 22 0 [], .load 112 111 plain, .bin 113 .iAdd 112 110, .bin 114 .iAdd 113 97, .ptrChain 115 22 4
    [], .load 116 115 plain, .bin 117 .uMin 114 116, .ptrChain 118 68 0 [⟨92, 4, none, false⟩], .store 118 117
    plain], term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(24, .scalar (.u32 2)), (31, .scalar (.u32 3)), (34, .scalar (.u32 31)), (39, .scalar (.u32 4)), (49, .scalar
      (.u32 2)), (50, .scalar (.u32 264)), (62, .scalar (.u32 0)), (69, .scalar (.u32 0)), (77, .scalar (.u32 1)),
      (22, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (42, .scalar (.ptr ⟨.workgroup, 42, 0, .u32⟩)), (68,
      .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(88, .localInvocationIndex, 0), (89, .subgroupLocalInvocationId, 0), (90, .subgroupId, 0)]
  localSize := (128, 1, 1)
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

end LeanSpv.Verify.FissionScan
