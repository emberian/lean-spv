import LeanSpv.Verify.ViewLiteral

/-!
# The binary behind `LtHashReduce` (`LeanSpv.Verify.LtHashReduceBinary`)

`words` is `tests/fixtures/lthash_reduce.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.LtHashReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute lthash_reduce.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 165, 0, 131089, 1, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622, 0, 1,
  589839, 5, 4, 1852399981, 0, 33, 63, 73, 134, 393232, 4, 17, 128, 1, 1, 262215, 33, 11, 29, 262215, 70, 6, 4,
  196679, 71, 2, 262216, 71, 0, 24, 327752, 71, 0, 35, 0, 196679, 73, 24, 262215, 73, 33, 0, 262215, 73, 34, 0,
  262215, 131, 6, 4, 196679, 132, 2, 262216, 132, 0, 25, 327752, 132, 0, 35, 0, 196679, 134, 25, 262215, 134, 33, 1,
  262215, 134, 34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 262187, 6, 17, 65535, 262187, 6, 21, 4294901760,
  262176, 32, 1, 6, 262203, 32, 33, 1, 262165, 35, 32, 1, 262187, 35, 36, 5, 262187, 6, 40, 31, 262187, 6, 42, 4,
  262187, 6, 45, 0, 131092, 46, 262187, 6, 58, 128, 262172, 59, 6, 58, 262187, 6, 60, 3, 262172, 61, 59, 60, 262176,
  62, 4, 61, 262203, 62, 63, 4, 262187, 6, 65, 1, 196637, 70, 6, 196638, 71, 70, 262176, 72, 12, 71, 262203, 72, 73,
  12, 262187, 35, 74, 0, 262176, 83, 12, 6, 262176, 86, 4, 6, 262187, 35, 89, 1, 262187, 6, 91, 2, 262187, 6, 92,
  264, 196637, 131, 6, 196638, 132, 131, 262176, 133, 12, 132, 262203, 133, 134, 12, 327734, 2, 4, 0, 3, 131320, 5,
  262205, 6, 34, 33, 327874, 6, 37, 34, 36, 327879, 6, 41, 34, 40, 327812, 6, 43, 41, 42, 327852, 46, 47, 37, 45,
  196855, 49, 0, 262394, 47, 48, 49, 131320, 48, 131321, 51, 131320, 51, 458997, 6, 160, 45, 48, 90, 52, 327856, 46,
  57, 160, 42, 262390, 53, 52, 0, 262394, 57, 52, 53, 131320, 52, 327810, 6, 66, 37, 65, 327808, 6, 69, 43, 160,
  327812, 6, 78, 37, 58, 327808, 6, 80, 78, 43, 327808, 6, 82, 80, 160, 393281, 83, 84, 73, 74, 82, 262205, 6, 85,
  84, 393281, 86, 87, 63, 66, 69, 196670, 87, 85, 327808, 6, 90, 160, 89, 131321, 51, 131320, 53, 131321, 49,
  131320, 49, 262368, 91, 91, 92, 327850, 46, 94, 37, 45, 196855, 96, 0, 262394, 94, 95, 96, 131320, 95, 131321, 98,
  131320, 98, 458997, 6, 161, 45, 95, 141, 101, 327856, 46, 104, 161, 42, 262390, 100, 101, 0, 262394, 104, 99, 100,
  131320, 99, 327808, 6, 108, 43, 161, 393281, 83, 109, 73, 74, 108, 262205, 6, 110, 109, 131321, 112, 131320, 112,
  458997, 6, 164, 110, 99, 159, 113, 458997, 6, 162, 45, 99, 130, 113, 327856, 46, 118, 162, 60, 262390, 114, 113,
  0, 262394, 118, 113, 114, 131320, 113, 393281, 86, 126, 63, 162, 108, 262205, 6, 127, 126, 327808, 6, 150, 164,
  127, 327879, 6, 151, 150, 17, 327879, 6, 153, 164, 21, 327879, 6, 155, 127, 21, 327808, 6, 156, 153, 155, 327877,
  6, 159, 156, 151, 327808, 6, 130, 162, 89, 131321, 112, 131320, 114, 393281, 83, 139, 134, 74, 108, 196670, 139,
  164, 131321, 101, 131320, 101, 327808, 6, 141, 161, 89, 131321, 98, 131320, 100, 131321, 96, 131320, 96, 65789,
  65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 165, body := [.variable 33 .private_ .u32 1, .store 33 166 plain], term := .branch 167 },
  { label := 167, merge := .selectionMerge 188, body := [.load 168 33 plain, .bin 169 .shiftRightLogical 168 36,
    .bin 170 .bitwiseAnd 168 40, .bin 171 .iMul 170 42, .bin 172 .uGreaterThan 169 45],
    term := .branchCond 172 173 188 },
  { label := 173, term := .branch 174 },
  { label := 174, merge := .loopMerge 187 177, phis := [⟨175, [(45, 173), (186, 177)]⟩], body := [.bin 176
    .uLessThan 175 42], term := .branchCond 176 177 187 },
  { label := 177, body := [.bin 178 .iSub 169 65, .bin 179 .iAdd 171 175, .bin 180 .iMul 169 58, .bin 181 .iAdd 180
    171, .bin 182 .iAdd 181 175, .ptrChain 183 73 0 [⟨182, 4, none, false⟩], .load 184 183 plain, .ptrChain 185 63 0
    [⟨178, 512, some 3, false⟩, ⟨179, 4, some 128, false⟩], .store 185 184 ldsW, .bin 186 .iAdd 175 89],
    term := .branch 174 },
  { label := 187, term := .branch 188 },
  { label := 188, merge := .selectionMerge 217, body := [.controlBarrier .workgroup .workgroup ⟨264⟩, .bin 189
    .iEqual 169 45], term := .branchCond 189 190 217 },
  { label := 190, term := .branch 191 },
  { label := 191, merge := .loopMerge 216 214, phis := [⟨192, [(45, 190), (215, 214)]⟩], body := [.bin 193
    .uLessThan 192 42], term := .branchCond 193 194 216 },
  { label := 194, body := [.bin 195 .iAdd 171 192, .ptrChain 196 73 0 [⟨195, 4, none, false⟩], .load 197 196 plain],
    term := .branch 198 },
  { label := 198, merge := .loopMerge 212 202, phis := [⟨199, [(197, 194), (210, 202)]⟩, ⟨200, [(45, 194), (211,
    202)]⟩], body := [.bin 201 .uLessThan 200 60], term := .branchCond 201 202 212 },
  { label := 202, body := [.ptrChain 203 63 0 [⟨200, 512, some 3, false⟩, ⟨195, 4, some 128, false⟩], .load 204 203
    ldsR, .bin 205 .iAdd 199 204, .bin 206 .bitwiseAnd 205 17, .bin 207 .bitwiseAnd 199 21, .bin 208 .bitwiseAnd 204
    21, .bin 209 .iAdd 207 208, .bin 210 .bitwiseOr 209 206, .bin 211 .iAdd 200 89], term := .branch 198 },
  { label := 212, body := [.ptrChain 213 134 0 [⟨195, 4, none, false⟩], .store 213 199 plain], term := .branch 214 },
  { label := 214, body := [.bin 215 .iAdd 192 89], term := .branch 191 },
  { label := 216, term := .branch 217 },
  { label := 217, term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(17, .scalar (.u32 65535)), (21, .scalar (.u32 4294901760)), (36, .scalar (.u32 5)), (40, .scalar (.u32 31)),
      (42, .scalar (.u32 4)), (45, .scalar (.u32 0)), (58, .scalar (.u32 128)), (60, .scalar (.u32 3)), (65, .scalar
      (.u32 1)), (74, .scalar (.u32 0)), (89, .scalar (.u32 1)), (91, .scalar (.u32 2)), (92, .scalar (.u32 264)),
      (63, .scalar (.ptr ⟨.workgroup, 63, 0, .u32⟩)), (73, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (134,
      .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(166, .localInvocationIndex, 0)]
  localSize := (128, 1, 1)
  buffers := [(.workgroup, 63, 0, 63), (.storageBuffer, 0, 0, 0), (.storageBuffer, 1, 0, 1)]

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

end LeanSpv.Verify.LtHashReduce
