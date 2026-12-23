import LeanSpv.Verify.ViewLiteral

/-!
# The binary behind `SubgroupReduce` (`LeanSpv.Verify.SubgroupReduceBinary`)

`words` is `tests/fixtures/subgroup_reduce.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.SubgroupReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute subgroup_reduce.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 55, 0, 131089, 1, 131089, 61, 131089, 63, 393227, 1, 1280527431, 1685353262, 808793134,
  0, 196622, 0, 1, 720911, 5, 4, 1852399981, 0, 12, 16, 23, 33, 34, 47, 393232, 4, 17, 64, 1, 1, 262215, 9, 6, 4,
  196679, 10, 2, 262216, 10, 0, 24, 327752, 10, 0, 35, 0, 196679, 12, 24, 262215, 12, 33, 0, 262215, 12, 34, 0,
  262215, 16, 11, 29, 196679, 23, 0, 262215, 23, 11, 41, 196679, 24, 0, 262215, 34, 11, 40, 262215, 44, 6, 4,
  196679, 45, 2, 262216, 45, 0, 25, 327752, 45, 0, 35, 0, 196679, 47, 25, 262215, 47, 33, 1, 262215, 47, 34, 0,
  131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 196637, 9, 6, 196638, 10, 9, 262176, 11, 12, 10, 262203, 11, 12, 12,
  262165, 13, 32, 1, 262187, 13, 14, 0, 262176, 15, 1, 6, 262203, 15, 16, 1, 262176, 18, 12, 6, 262187, 6, 21, 3,
  262203, 15, 23, 1, 262187, 6, 25, 0, 131092, 26, 262187, 6, 30, 2, 262172, 31, 6, 30, 262176, 32, 4, 31, 262203,
  32, 33, 4, 262203, 15, 34, 1, 262176, 37, 4, 6, 262187, 6, 39, 264, 196637, 44, 6, 196638, 45, 44, 262176, 46, 12,
  45, 262203, 46, 47, 12, 262187, 13, 50, 1, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 17, 16, 393281, 18, 19, 12,
  14, 17, 262205, 6, 20, 19, 393565, 6, 22, 21, 0, 20, 262205, 6, 24, 23, 327850, 26, 27, 24, 25, 196855, 29, 0,
  262394, 27, 28, 29, 131320, 28, 262205, 6, 35, 34, 327745, 37, 38, 33, 35, 196670, 38, 22, 131321, 29, 131320, 29,
  262368, 30, 30, 39, 327850, 26, 41, 17, 25, 196855, 43, 0, 262394, 41, 42, 43, 131320, 42, 327745, 37, 48, 33, 14,
  262205, 6, 49, 48, 327745, 37, 51, 33, 50, 262205, 6, 52, 51, 327808, 6, 53, 49, 52, 393281, 18, 54, 47, 14, 14,
  196670, 54, 53, 131321, 43, 131320, 43, 65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 55, body := [.variable 16 .private_ .u32 1, .store 16 56 plain, .variable 23 .private_ .u32 1, .store
    23 57 plain, .variable 34 .private_ .u32 1, .store 34 58 plain], term := .branch 59 },
  { label := 59, merge := .selectionMerge 69, body := [.load 60 16 plain, .ptrChain 61 12 0 [⟨60, 4, none, false⟩],
    .load 62 61 plain, .group 63 (.arith .iAdd .reduce 0) [62], .load 64 23 plain, .bin 65 .iEqual 64 25],
    term := .branchCond 65 66 69 },
  { label := 66, body := [.load 67 34 plain, .ptrChain 68 33 0 [⟨67, 4, some 2, false⟩], .store 68 63 ldsW],
    term := .branch 69 },
  { label := 69, merge := .selectionMerge 78, body := [.controlBarrier .workgroup .workgroup ⟨264⟩, .bin 70 .iEqual
    60 25], term := .branchCond 70 71 78 },
  { label := 71, body := [.ptrChain 72 33 0 [], .load 73 72 ldsR, .ptrChain 74 33 4 [], .load 75 74 ldsR, .bin 76
    .iAdd 73 75, .ptrChain 77 47 0 [], .store 77 76 plain], term := .branch 78 },
  { label := 78, term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(14, .scalar (.u32 0)), (21, .scalar (.u32 3)), (25, .scalar (.u32 0)), (30, .scalar (.u32 2)), (39, .scalar
      (.u32 264)), (50, .scalar (.u32 1)), (12, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (33, .scalar (.ptr
      ⟨.workgroup, 33, 0, .u32⟩)), (47, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(56, .localInvocationIndex, 0), (57, .subgroupLocalInvocationId, 0), (58, .subgroupId, 0)]
  localSize := (64, 1, 1)
  buffers := [(.storageBuffer, 0, 0, 0), (.workgroup, 33, 0, 33), (.storageBuffer, 1, 0, 1)]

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

end LeanSpv.Verify.SubgroupReduce
