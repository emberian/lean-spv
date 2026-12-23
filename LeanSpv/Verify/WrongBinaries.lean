import LeanSpv.Verify.KernelSound

/-!
# Binaries of wrong kernels (`LeanSpv.Verify.WrongBinaries`)

Three compiled shaders that `spirv-val` accepts and that must not be used. The test suite compares the words with
`tests/fixtures/{missing_barrier,divergent_barrier,inactive_shuffle}.spv`. `LeanSpv.Verify.KernelTeeth` proves what
is wrong with them.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

namespace MissingBarrier

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute -DLANES=8 -DNO_BARRIER subgroup_reduce.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 54, 0, 131089, 1, 131089, 61, 131089, 63, 393227, 1, 1280527431, 1685353262,
  808793134, 0, 196622, 0, 1, 720911, 5, 4, 1852399981, 0, 12, 16, 23, 33, 34, 46, 393232, 4, 17, 8, 1, 1, 262215,
  9, 6, 4, 196679, 10, 2, 262216, 10, 0, 24, 327752, 10, 0, 35, 0, 196679, 12, 24, 262215, 12, 33, 0, 262215, 12,
  34, 0, 262215, 16, 11, 29, 196679, 23, 0, 262215, 23, 11, 41, 196679, 24, 0, 262215, 34, 11, 40, 262215, 43, 6,
  4, 196679, 44, 2, 262216, 44, 0, 25, 327752, 44, 0, 35, 0, 196679, 46, 25, 262215, 46, 33, 1, 262215, 46, 34, 0,
  131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 196637, 9, 6, 196638, 10, 9, 262176, 11, 12, 10, 262203, 11, 12, 12,
  262165, 13, 32, 1, 262187, 13, 14, 0, 262176, 15, 1, 6, 262203, 15, 16, 1, 262176, 18, 12, 6, 262187, 6, 21, 3,
  262203, 15, 23, 1, 262187, 6, 25, 0, 131092, 26, 262187, 6, 30, 2, 262172, 31, 6, 30, 262176, 32, 4, 31, 262203,
  32, 33, 4, 262203, 15, 34, 1, 262176, 37, 4, 6, 196637, 43, 6, 196638, 44, 43, 262176, 45, 12, 44, 262203, 45,
  46, 12, 262187, 13, 49, 1, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 17, 16, 393281, 18, 19, 12, 14, 17, 262205,
  6, 20, 19, 393565, 6, 22, 21, 0, 20, 262205, 6, 24, 23, 327850, 26, 27, 24, 25, 196855, 29, 0, 262394, 27, 28,
  29, 131320, 28, 262205, 6, 35, 34, 327745, 37, 38, 33, 35, 196670, 38, 22, 131321, 29, 131320, 29, 327850, 26,
  40, 17, 25, 196855, 42, 0, 262394, 40, 41, 42, 131320, 41, 327745, 37, 47, 33, 14, 262205, 6, 48, 47, 327745,
  37, 50, 33, 49, 262205, 6, 51, 50, 327808, 6, 52, 48, 51, 393281, 18, 53, 46, 14, 14, 196670, 53, 52, 131321,
  42, 131320, 42, 65789, 65592
]

def prog : Prog := ⟨[
  { label := 54, body := [.variable 16 .private_ .u32 1, .store 16 55 plain, .variable 23 .private_ .u32 1, .store
    23 56 plain, .variable 34 .private_ .u32 1, .store 34 57 plain], term := .branch 58 },
  { label := 58, merge := .selectionMerge 68, body := [.load 59 16 plain, .ptrChain 60 12 0 [⟨59, 4, none, false⟩], .load
    61 60 plain, .group 62 (.arith .iAdd .reduce 0) [61], .load 63 23 plain, .bin 64 .iEqual 63 25], term := .branchCond 64 65 68 },
  { label := 65, body := [.load 66 34 plain, .ptrChain 67 33 0 [⟨66, 4, some 2, false⟩], .store 67 62 ldsW], term := .branch 68 },
  { label := 68, merge := .selectionMerge 77, body := [.bin 69 .iEqual 59 25], term := .branchCond 69 70 77 },
  { label := 70, body := [.ptrChain 71 33 0 [], .load 72 71 ldsR, .ptrChain 73 33 4 [], .load 74 73 ldsR, .bin 75
    .iAdd 72 74, .ptrChain 76 46 0 [], .store 76 75 plain], term := .branch 77 },
  { label := 77, term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(14, .scalar (.u32 0)), (21, .scalar (.u32 3)), (25, .scalar (.u32 0)), (30, .scalar (.u32 2)), (49, .scalar
      (.u32 1)), (12, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (33, .scalar (.ptr ⟨.workgroup, 33, 0,
      .u32⟩)), (46, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(55, .localInvocationIndex, 0), (56, .subgroupLocalInvocationId, 0), (57, .subgroupId, 0)]
  localSize := (8, 1, 1)
  buffers := [(.storageBuffer, 0, 0, 0), (.workgroup, 33, 0, 33), (.storageBuffer, 1, 0, 1)]

set_option maxRecDepth 100000 in
/-- `words` is a valid Vulkan module, and lifting it gives `entry`. -/
theorem binary : CompilesTo words entry := compilesTo (by decide +kernel)

#leanspv_verify_axioms binary

end MissingBarrier

namespace DivergentBarrier

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute divergent_barrier.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 28, 0, 131089, 1, 131089, 61, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622,
  0, 1, 524303, 5, 4, 1852399981, 0, 8, 20, 23, 393232, 4, 17, 4, 1, 1, 196679, 8, 0, 262215, 8, 11, 41, 196679,
  9, 0, 262215, 17, 6, 4, 196679, 18, 2, 327752, 18, 0, 35, 0, 262215, 20, 33, 0, 262215, 20, 34, 0, 262215, 23,
  11, 29, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 262176, 7, 1, 6, 262203, 7, 8, 1, 262187, 6, 10, 0, 131092,
  11, 262187, 6, 15, 2, 262187, 6, 16, 264, 196637, 17, 6, 196638, 18, 17, 262176, 19, 12, 18, 262203, 19, 20, 12,
  262165, 21, 32, 1, 262187, 21, 22, 0, 262203, 7, 23, 1, 262187, 6, 25, 1, 262176, 26, 12, 6, 327734, 2, 4, 0, 3,
  131320, 5, 262205, 6, 9, 8, 327850, 11, 12, 9, 10, 196855, 14, 0, 262394, 12, 13, 14, 131320, 13, 262368, 15,
  15, 16, 131321, 14, 131320, 14, 262205, 6, 24, 23, 393281, 26, 27, 20, 22, 24, 196670, 27, 25, 65789, 65592
]

def prog : Prog := ⟨[
  { label := 28, body := [.variable 8 .private_ .u32 1, .store 8 29 plain, .variable 23 .private_ .u32 1, .store
    23 30 plain], term := .branch 31 },
  { label := 31, merge := .selectionMerge 35, body := [.load 32 8 plain, .bin 33 .iEqual 32 10], term := .branchCond 33 34 35 },
  { label := 34, body := [.controlBarrier .workgroup .workgroup ⟨264⟩], term := .branch 35 },
  { label := 35, body := [.load 36 23 plain, .ptrChain 37 20 0 [⟨36, 4, none, false⟩], .store 37 25 plain], term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(10, .scalar (.u32 0)), (15, .scalar (.u32 2)), (16, .scalar (.u32 264)), (22, .scalar (.u32 0)), (25,
      .scalar (.u32 1)), (20, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩))]
  builtIns := [(29, .subgroupLocalInvocationId, 0), (30, .localInvocationIndex, 0)]
  localSize := (4, 1, 1)
  buffers := [(.storageBuffer, 0, 0, 0)]

set_option maxRecDepth 100000 in
/-- `words` is a valid Vulkan module, and lifting it gives `entry`. -/
theorem binary : CompilesTo words entry := compilesTo (by decide +kernel)

#leanspv_verify_axioms binary

end DivergentBarrier

namespace InactiveShuffle

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute inactive_shuffle.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 35, 0, 131089, 1, 131089, 61, 131089, 65, 393227, 1, 1280527431, 1685353262,
  808793134, 0, 196622, 0, 1, 458767, 5, 4, 1852399981, 0, 10, 23, 393232, 4, 17, 2, 1, 1, 196679, 10, 0, 262215,
  10, 11, 41, 196679, 11, 0, 262215, 20, 6, 4, 196679, 21, 2, 327752, 21, 0, 35, 0, 262215, 23, 33, 0, 262215, 23,
  34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 262176, 9, 1, 6, 262203, 9, 10, 1, 262187, 6, 13, 1, 262187,
  6, 15, 0, 131092, 16, 196637, 20, 6, 196638, 21, 20, 262176, 22, 12, 21, 262203, 22, 23, 12, 262165, 24, 32, 1,
  262187, 24, 25, 0, 262176, 28, 12, 6, 262187, 6, 33, 3, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 11, 10,
  327879, 6, 14, 11, 13, 327850, 16, 17, 14, 15, 196855, 19, 0, 262394, 17, 18, 19, 131320, 18, 393281, 28, 29,
  23, 25, 11, 262205, 6, 30, 29, 327808, 6, 32, 11, 13, 393561, 6, 34, 33, 30, 32, 196670, 29, 34, 131321, 19,
  131320, 19, 65789, 65592
]

def prog : Prog := ⟨[
  { label := 35, body := [.variable 10 .private_ .u32 1, .store 10 36 plain], term := .branch 37 },
  { label := 37, merge := .selectionMerge 46, body := [.load 38 10 plain, .bin 39 .bitwiseAnd 38 13, .bin 40
    .iEqual 39 15], term := .branchCond 40 41 46 },
  { label := 41, body := [.ptrChain 42 23 0 [⟨38, 4, none, false⟩], .load 43 42 plain, .bin 44 .iAdd 38 13, .group 45
    .shuffle [43, 44], .store 42 45 plain], term := .branch 46 },
  { label := 46, term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(13, .scalar (.u32 1)), (15, .scalar (.u32 0)), (25, .scalar (.u32 0)), (33, .scalar (.u32 3)), (23, .scalar
      (.ptr ⟨.storageBuffer, 0, 0, .u32⟩))]
  builtIns := [(36, .subgroupLocalInvocationId, 0)]
  localSize := (2, 1, 1)
  buffers := [(.storageBuffer, 0, 0, 0)]

set_option maxRecDepth 100000 in
/-- `words` is a valid Vulkan module, and lifting it gives `entry`. -/
theorem binary : CompilesTo words entry := compilesTo (by decide +kernel)

#leanspv_verify_axioms binary

end InactiveShuffle

end LeanSpv.Verify
