import LeanSpv.Verify.ViewLiteral

/-!
# The byte tables of a GKR layer over GF(2^192) (`LeanSpv.Verify.KeccakGkrLut192Binary`)

`words` is `tests/fixtures/dsig_keccak_gkr_lut_192.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.KeccakGkrLut192

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslang -V --target-env vulkan1.2 -I. -DBX_LIMBS=3 keccak_gkr_lut.comp`. -/
def words : Array UInt32 := #[
  119734787, 66816, 524299, 87, 0, 131089, 1, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622, 0, 1, 524303,
  5, 4, 1852399981, 0, 11, 60, 81, 393232, 4, 17, 64, 1, 1, 196611, 2, 460, 458756, 1096764487, 1734296146,
  1935635824, 1701077352, 1852399474, 3421812, 655364, 1197427783, 1279741775, 1885560645, 1953718128, 1600482425,
  1701734764, 1919509599, 1769235301, 25974, 524292, 1197427783, 1279741775, 1852399429, 1685417059, 1768185701,
  1952671090, 6649449, 262149, 4, 1852399981, 0, 196613, 8, 105, 524293, 11, 1197436007, 1633841004, 1986939244,
  1952539503, 1231974249, 68, 196613, 23, 101, 196613, 27, 119, 196613, 32, 100, 196613, 36, 118, 196613, 40, 120,
  196613, 41, 116, 262149, 58, 1717923651, 0, 327686, 58, 0, 1717923683, 0, 196613, 60, 0, 196613, 79, 7632204,
  262150, 79, 0, 7632236, 196613, 81, 0, 262215, 11, 11, 28, 262215, 57, 6, 4, 262216, 58, 0, 24, 327752, 58, 0, 35,
  0, 196679, 58, 2, 262215, 60, 34, 0, 262215, 60, 33, 0, 262215, 78, 6, 4, 262216, 79, 0, 25, 327752, 79, 0, 35, 0,
  196679, 79, 2, 262215, 81, 34, 0, 262215, 81, 33, 1, 262215, 86, 11, 25, 131091, 2, 196641, 3, 2, 262165, 6, 32,
  0, 262176, 7, 7, 6, 262167, 9, 6, 3, 262176, 10, 1, 9, 262203, 10, 11, 1, 262187, 6, 12, 0, 262176, 13, 1, 6,
  262187, 6, 17, 49152, 131092, 18, 262187, 6, 25, 6, 262187, 6, 34, 8, 262187, 6, 38, 255, 262187, 6, 52, 1,
  196637, 57, 6, 196638, 58, 57, 262176, 59, 12, 58, 262203, 59, 60, 12, 262165, 61, 32, 1, 262187, 61, 62, 0,
  262176, 70, 12, 6, 262187, 61, 76, 1, 196637, 78, 6, 196638, 79, 78, 262176, 80, 12, 79, 262203, 80, 81, 12,
  262187, 6, 85, 64, 393260, 9, 86, 85, 52, 52, 327734, 2, 4, 0, 3, 131320, 5, 262203, 7, 8, 7, 262203, 7, 23, 7,
  262203, 7, 27, 7, 262203, 7, 32, 7, 262203, 7, 36, 7, 262203, 7, 40, 7, 262203, 7, 41, 7, 327745, 13, 14, 11, 12,
  262205, 6, 15, 14, 196670, 8, 15, 262205, 6, 16, 8, 327854, 18, 19, 16, 17, 196855, 21, 0, 262394, 19, 20, 21,
  131320, 20, 65789, 131320, 21, 262205, 6, 24, 8, 327814, 6, 26, 24, 25, 196670, 23, 26, 262205, 6, 28, 8, 262205,
  6, 29, 23, 327812, 6, 30, 25, 29, 327810, 6, 31, 28, 30, 196670, 27, 31, 262205, 6, 33, 23, 327874, 6, 35, 33, 34,
  196670, 32, 35, 262205, 6, 37, 23, 327879, 6, 39, 37, 38, 196670, 36, 39, 196670, 40, 12, 196670, 41, 12, 131321,
  42, 131320, 42, 262390, 44, 45, 0, 131321, 46, 131320, 46, 262205, 6, 47, 41, 327856, 18, 48, 47, 34, 262394, 48,
  43, 44, 131320, 43, 262205, 6, 49, 36, 262205, 6, 50, 41, 327874, 6, 51, 49, 50, 327879, 6, 53, 51, 52, 327851,
  18, 54, 53, 12, 196855, 56, 0, 262394, 54, 55, 56, 131320, 55, 262205, 6, 63, 32, 327812, 6, 64, 34, 63, 262205,
  6, 65, 41, 327808, 6, 66, 64, 65, 327812, 6, 67, 66, 25, 262205, 6, 68, 27, 327808, 6, 69, 67, 68, 393281, 70, 71,
  60, 62, 69, 262205, 6, 72, 71, 262205, 6, 73, 40, 327878, 6, 74, 73, 72, 196670, 40, 74, 131321, 56, 131320, 56,
  131321, 45, 131320, 45, 262205, 6, 75, 41, 327808, 6, 77, 75, 76, 196670, 41, 77, 131321, 42, 131320, 44, 262205,
  6, 82, 8, 262205, 6, 83, 40, 393281, 70, 84, 81, 62, 82, 196670, 84, 83, 65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 87, body := [.variable 11 .private_ .u32 3, .store 11 88 plain, .ptrChain 90 11 4 [], .store 90 89
    plain, .ptrChain 92 11 8 [], .store 92 91 plain], term := .branch 93 },
  { label := 93, merge := .selectionMerge 106, body := [.variable 94 .function .u32 1, .variable 95 .function .u32
    1, .variable 96 .function .u32 1, .variable 97 .function .u32 1, .variable 98 .function .u32 1, .variable 99
    .function .u32 1, .variable 100 .function .u32 1, .ptrChain 101 11 0 [], .load 102 101 plain, .store 94 102
    plain, .load 103 94 plain, .bin 104 .uGreaterThanEqual 103 17], term := .branchCond 104 105 106 },
  { label := 105, term := .return_ },
  { label := 106, body := [.load 107 94 plain, .bin 108 .uDiv 107 25, .store 95 108 plain, .load 109 94 plain, .load
    110 95 plain, .bin 111 .iMul 25 110, .bin 112 .iSub 109 111, .store 96 112 plain, .load 113 95 plain, .bin 114
    .shiftRightLogical 113 34, .store 97 114 plain, .load 115 95 plain, .bin 116 .bitwiseAnd 115 38, .store 98 116
    plain, .store 99 12 plain, .store 100 12 plain], term := .branch 117 },
  { label := 117, merge := .loopMerge 143 140, term := .branch 118 },
  { label := 118, body := [.load 119 100 plain, .bin 120 .uLessThan 119 34], term := .branchCond 120 121 143 },
  { label := 121, merge := .selectionMerge 139, body := [.load 122 98 plain, .load 123 100 plain, .bin 124
    .shiftRightLogical 122 123, .bin 125 .bitwiseAnd 124 52, .bin 126 .iNotEqual 125 12],
    term := .branchCond 126 127 139 },
  { label := 127, body := [.load 128 97 plain, .bin 129 .iMul 34 128, .load 130 100 plain, .bin 131 .iAdd 129 130,
    .bin 132 .iMul 131 25, .load 133 96 plain, .bin 134 .iAdd 132 133, .ptrChain 135 60 0 [⟨134, 4, none, false⟩],
    .load 136 135 plain, .load 137 99 plain, .bin 138 .bitwiseXor 137 136, .store 99 138 plain],
    term := .branch 139 },
  { label := 139, term := .branch 140 },
  { label := 140, body := [.load 141 100 plain, .bin 142 .iAdd 141 76, .store 100 142 plain], term := .branch 117 },
  { label := 143, body := [.load 144 94 plain, .load 145 99 plain, .ptrChain 146 81 0 [⟨144, 4, none, false⟩],
    .store 146 145 plain], term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(12, .scalar (.u32 0)), (17, .scalar (.u32 49152)), (25, .scalar (.u32 6)), (34, .scalar (.u32 8)), (38,
      .scalar (.u32 255)), (52, .scalar (.u32 1)), (62, .scalar (.u32 0)), (76, .scalar (.u32 1)), (85, .scalar
      (.u32 64)), (86, .comp [.u32 64, .u32 1, .u32 1]), (60, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (81,
      .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(88, .globalInvocationId, 0), (89, .globalInvocationId, 1), (91, .globalInvocationId, 2)]
  localSize := (64, 1, 1)
  buffers := [(.storageBuffer, 0, 0, 0), (.storageBuffer, 1, 0, 1)]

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

end LeanSpv.Verify.KeccakGkrLut192
