import LeanSpv.Verify.ViewLiteral

/-!
# The binary of the additive butterfly over GF(2^64) (`LeanSpv.Verify.Gf2_64ClmulBinary`)

`words` is `tests/fixtures/gf2_64_butterfly.spv`, which the test suite compares with this file. Written by
`scripts/embed_kernel.py`.
-/

namespace LeanSpv.Verify.Gf2_64Clmul

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute gf2_64_butterfly.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 406, 0, 131089, 1, 131089, 11, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622,
  0, 1, 524303, 5, 4, 1852399981, 0, 189, 195, 205, 393232, 4, 17, 32, 1, 1, 262215, 189, 11, 29, 262215, 192, 6, 8,
  196679, 193, 2, 262216, 193, 0, 24, 327752, 193, 0, 35, 0, 196679, 195, 24, 262215, 195, 33, 0, 262215, 195, 34,
  0, 262215, 202, 6, 8, 196679, 203, 2, 327752, 203, 0, 35, 0, 262215, 205, 33, 1, 262215, 205, 34, 0, 131091, 2,
  196641, 3, 2, 262165, 6, 64, 0, 262165, 22, 32, 1, 262187, 22, 23, 1, 262187, 22, 27, 63, 262187, 22, 31, 2,
  262187, 22, 35, 62, 262187, 22, 39, 3, 262187, 22, 43, 61, 327723, 6, 45, 0, 0, 262165, 46, 32, 0, 262187, 46, 49,
  0, 262187, 46, 56, 64, 131092, 57, 262187, 46, 64, 15, 262187, 46, 68, 1, 262187, 46, 144, 4, 262187, 22, 149, 4,
  262187, 22, 161, 60, 262176, 188, 1, 46, 262203, 188, 189, 1, 196637, 192, 6, 196638, 193, 192, 262176, 194, 12,
  193, 262203, 194, 195, 12, 262187, 22, 196, 0, 262176, 198, 12, 6, 196637, 202, 6, 196638, 203, 202, 262176, 204,
  12, 203, 262203, 204, 205, 12, 262187, 46, 206, 2, 327734, 2, 4, 0, 3, 131320, 5, 262205, 46, 190, 189, 393281,
  198, 199, 195, 196, 190, 262205, 6, 200, 199, 327812, 46, 208, 206, 190, 393281, 198, 209, 205, 196, 208, 262205,
  6, 210, 209, 327808, 46, 214, 208, 68, 393281, 198, 215, 205, 196, 214, 262205, 6, 216, 215, 327876, 6, 266, 200,
  23, 327874, 6, 268, 200, 27, 327876, 6, 270, 200, 31, 327874, 6, 272, 200, 35, 327876, 6, 274, 200, 39, 327874, 6,
  276, 200, 43, 131321, 277, 131320, 277, 458997, 6, 402, 45, 5, 405, 358, 458997, 6, 401, 45, 5, 404, 358, 458997,
  46, 400, 49, 5, 360, 358, 327856, 57, 280, 400, 56, 262390, 361, 358, 2, 262394, 280, 281, 361, 131320, 281,
  327874, 6, 284, 216, 400, 262257, 46, 285, 284, 327879, 46, 286, 285, 64, 327879, 46, 288, 285, 68, 262257, 6,
  289, 288, 327810, 6, 290, 45, 289, 327874, 46, 292, 286, 23, 327879, 46, 293, 292, 68, 262257, 6, 294, 293,
  327810, 6, 295, 45, 294, 327874, 46, 297, 286, 31, 327879, 46, 298, 297, 68, 262257, 6, 299, 298, 327810, 6, 300,
  45, 299, 327874, 46, 302, 286, 39, 327879, 46, 303, 302, 68, 262257, 6, 304, 303, 327810, 6, 305, 45, 304, 327879,
  6, 308, 200, 290, 327879, 6, 311, 266, 295, 327878, 6, 312, 308, 311, 327879, 6, 315, 270, 300, 327878, 6, 316,
  312, 315, 327879, 6, 319, 274, 305, 327878, 6, 320, 316, 319, 327879, 6, 323, 268, 295, 327879, 6, 326, 272, 300,
  327878, 6, 327, 323, 326, 327879, 6, 330, 276, 305, 327878, 6, 331, 327, 330, 327850, 57, 333, 400, 49, 196855,
  357, 0, 262394, 333, 334, 341, 131320, 334, 327878, 6, 337, 401, 320, 327878, 6, 340, 402, 331, 131321, 357,
  131320, 341, 327876, 6, 344, 320, 400, 327878, 6, 346, 401, 344, 327876, 6, 349, 331, 400, 327810, 46, 352, 56,
  400, 327874, 6, 353, 320, 352, 327877, 6, 354, 349, 353, 327878, 6, 356, 402, 354, 131321, 357, 131320, 357,
  458997, 6, 405, 340, 334, 356, 341, 458997, 6, 404, 337, 334, 346, 341, 131321, 358, 131320, 358, 327808, 46, 360,
  400, 144, 131321, 277, 131320, 361, 327876, 6, 368, 402, 149, 327876, 6, 370, 402, 39, 327878, 6, 371, 368, 370,
  327876, 6, 373, 402, 23, 327878, 6, 374, 371, 373, 327878, 6, 376, 374, 402, 327874, 6, 378, 402, 161, 327874, 6,
  380, 402, 43, 327878, 6, 381, 378, 380, 327874, 6, 383, 402, 27, 327878, 6, 384, 381, 383, 327876, 6, 386, 384,
  149, 327876, 6, 388, 384, 39, 327878, 6, 389, 386, 388, 327876, 6, 391, 384, 23, 327878, 6, 392, 389, 391, 327878,
  6, 394, 392, 384, 327878, 6, 397, 401, 376, 327878, 6, 399, 397, 394, 327878, 6, 235, 210, 399, 196670, 209, 235,
  327878, 6, 245, 235, 216, 196670, 215, 245, 65789, 65592
]

/-- Attributes of accesses to descriptors, and of loads and stores of `shared` variables. -/
def plain : Access := {}
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

def prog : Prog := ⟨[
  { label := 406, body := [.variable 189 .private_ .u32 1, .store 189 407 plain], term := .branch 408 },
  { label := 408, body := [.load 409 189 plain, .ptrChain 410 195 0 [⟨409, 8, none, false⟩], .load 411 410 plain,
    .bin 412 .iMul 206 409, .ptrChain 413 205 0 [⟨412, 8, none, false⟩], .load 414 413 plain, .bin 415 .iAdd 412 68,
    .ptrChain 416 205 0 [⟨415, 8, none, false⟩], .load 417 416 plain, .bin 418 .shiftLeftLogical 411 23, .bin 419
    .shiftRightLogical 411 27, .bin 420 .shiftLeftLogical 411 31, .bin 421 .shiftRightLogical 411 35, .bin 422
    .shiftLeftLogical 411 39, .bin 423 .shiftRightLogical 411 43], term := .branch 424 },
  { label := 424, merge := .loopMerge 477 475, phis := [⟨425, [(45, 408), (473, 475)]⟩, ⟨426, [(45, 408), (474,
    475)]⟩, ⟨427, [(49, 408), (476, 475)]⟩], body := [.bin 428 .uLessThan 427 56], term := .branchCond 428 429 477 },
  { label := 429, merge := .selectionMerge 472, body := [.bin 430 .shiftRightLogical 417 427, .un 431 (.uConvert
    .u32) 430, .bin 432 .bitwiseAnd 431 64, .bin 433 .bitwiseAnd 431 68, .un 434 (.uConvert .u64) 433, .bin 435
    .iSub 45 434, .bin 436 .shiftRightLogical 432 23, .bin 437 .bitwiseAnd 436 68, .un 438 (.uConvert .u64) 437,
    .bin 439 .iSub 45 438, .bin 440 .shiftRightLogical 432 31, .bin 441 .bitwiseAnd 440 68, .un 442 (.uConvert .u64)
    441, .bin 443 .iSub 45 442, .bin 444 .shiftRightLogical 432 39, .bin 445 .bitwiseAnd 444 68, .un 446 (.uConvert
    .u64) 445, .bin 447 .iSub 45 446, .bin 448 .bitwiseAnd 411 435, .bin 449 .bitwiseAnd 418 439, .bin 450
    .bitwiseXor 448 449, .bin 451 .bitwiseAnd 420 443, .bin 452 .bitwiseXor 450 451, .bin 453 .bitwiseAnd 422 447,
    .bin 454 .bitwiseXor 452 453, .bin 455 .bitwiseAnd 419 439, .bin 456 .bitwiseAnd 421 443, .bin 457 .bitwiseXor
    455 456, .bin 458 .bitwiseAnd 423 447, .bin 459 .bitwiseXor 457 458, .bin 460 .iEqual 427 49],
    term := .branchCond 460 461 464 },
  { label := 461, body := [.bin 462 .bitwiseXor 426 454, .bin 463 .bitwiseXor 425 459], term := .branch 472 },
  { label := 464, body := [.bin 465 .shiftLeftLogical 454 427, .bin 466 .bitwiseXor 426 465, .bin 467
    .shiftLeftLogical 459 427, .bin 468 .iSub 56 427, .bin 469 .shiftRightLogical 454 468, .bin 470 .bitwiseOr 467
    469, .bin 471 .bitwiseXor 425 470], term := .branch 472 },
  { label := 472, phis := [⟨473, [(463, 461), (471, 464)]⟩, ⟨474, [(462, 461), (466, 464)]⟩], term := .branch 475 },
  { label := 475, body := [.bin 476 .iAdd 427 144], term := .branch 424 },
  { label := 477, body := [.bin 478 .shiftLeftLogical 425 149, .bin 479 .shiftLeftLogical 425 39, .bin 480
    .bitwiseXor 478 479, .bin 481 .shiftLeftLogical 425 23, .bin 482 .bitwiseXor 480 481, .bin 483 .bitwiseXor 482
    425, .bin 484 .shiftRightLogical 425 161, .bin 485 .shiftRightLogical 425 43, .bin 486 .bitwiseXor 484 485, .bin
    487 .shiftRightLogical 425 27, .bin 488 .bitwiseXor 486 487, .bin 489 .shiftLeftLogical 488 149, .bin 490
    .shiftLeftLogical 488 39, .bin 491 .bitwiseXor 489 490, .bin 492 .shiftLeftLogical 488 23, .bin 493 .bitwiseXor
    491 492, .bin 494 .bitwiseXor 493 488, .bin 495 .bitwiseXor 426 483, .bin 496 .bitwiseXor 495 494, .bin 497
    .bitwiseXor 414 496, .store 413 497 plain, .bin 498 .bitwiseXor 497 417, .store 416 498 plain],
    term := .return_ }]⟩

/-- What the lifter makes of the entry point. -/
def entry : Entry where
  prog := prog
  consts :=
    [(23, .scalar (.u32 1)), (27, .scalar (.u32 63)), (31, .scalar (.u32 2)), (35, .scalar (.u32 62)), (39, .scalar
      (.u32 3)), (43, .scalar (.u32 61)), (45, .scalar (.u64 0)), (49, .scalar (.u32 0)), (56, .scalar (.u32 64)),
      (64, .scalar (.u32 15)), (68, .scalar (.u32 1)), (144, .scalar (.u32 4)), (149, .scalar (.u32 4)), (161,
      .scalar (.u32 60)), (196, .scalar (.u32 0)), (206, .scalar (.u32 2)), (195, .scalar (.ptr ⟨.storageBuffer, 0,
      0, .u64⟩)), (205, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u64⟩))]
  builtIns := [(407, .localInvocationIndex, 0)]
  localSize := (32, 1, 1)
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

end LeanSpv.Verify.Gf2_64Clmul
