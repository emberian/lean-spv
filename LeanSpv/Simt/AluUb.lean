import LeanSpv.Simt.Value

/-!
# Arithmetic with undefined behaviour (`LeanSpv.Simt.AluUb`)

The integer, logical, comparison and conversion instructions of SPIR-V compute shaders on 32- and
64-bit scalars, applied componentwise to vectors.
-/

namespace LeanSpv.Simt

/-- Two-operand instructions, named after their opcodes. -/
inductive BinOp where
  | iAdd | iSub | iMul | uDiv | uMod | sDiv | sRem
  | shiftLeftLogical | shiftRightLogical | shiftRightArithmetic
  | bitwiseAnd | bitwiseOr | bitwiseXor
  | iEqual | iNotEqual
  | uLessThan | uLessThanEqual | uGreaterThan | uGreaterThanEqual
  | sLessThan | sLessThanEqual | sGreaterThan | sGreaterThanEqual
  | logicalAnd | logicalOr | logicalEqual | logicalNotEqual
  | sMod
  /-- `GLSL.std.450` `UMin`, `UMax`, `SMin`, `SMax`. -/
  | uMin | uMax | sMin | sMax
  deriving DecidableEq, Repr, Inhabited

/-- One-operand instructions. `uConvert` and `sConvert` carry the result width. -/
inductive UnOp where
  | sNegate | not | logicalNot | bitCount
  | uConvert (ty : ElemTy)
  | sConvert (ty : ElemTy)
  | bitReverse
  /-- `GLSL.std.450` `FindILsb`, `FindUMsb`, `FindSMsb`, on 32-bit operands. -/
  | findILsb | findUMsb | findSMsb
  deriving DecidableEq, Repr, Inhabited

/-- The integer instructions at width `w`; `mk` injects an integer result. -/
def intBin {w : Nat} (mk : BitVec w → Scalar) (op : BinOp) (a b : BitVec w) : Res Scalar :=
  match op with
  | .iAdd => .ok (mk (a + b))
  | .iSub => .ok (mk (a - b))
  | .iMul => .ok (mk (a * b))
  | .uDiv => if b = 0 then .ub .divByZero else .ok (mk (a / b))
  | .uMod => if b = 0 then .ub .divByZero else .ok (mk (a % b))
  | .sDiv =>
    if b = 0 then .ub .divByZero
    else if a = BitVec.intMin w ∧ b = -1 then .ub .signedOverflow
    else .ok (mk (a.sdiv b))
  | .sRem =>
    if b = 0 then .ub .divByZero
    else if a = BitVec.intMin w ∧ b = -1 then .ub .signedOverflow
    else .ok (mk (a.srem b))
  | .bitwiseAnd => .ok (mk (a &&& b))
  | .bitwiseOr => .ok (mk (a ||| b))
  | .bitwiseXor => .ok (mk (a ^^^ b))
  | .iEqual => .ok (.bool (a == b))
  | .iNotEqual => .ok (.bool (a != b))
  | .uLessThan => .ok (.bool (a.ult b))
  | .uLessThanEqual => .ok (.bool (a.ule b))
  | .uGreaterThan => .ok (.bool (b.ult a))
  | .uGreaterThanEqual => .ok (.bool (b.ule a))
  | .sLessThan => .ok (.bool (a.slt b))
  | .sLessThanEqual => .ok (.bool (a.sle b))
  | .sGreaterThan => .ok (.bool (b.slt a))
  | .sGreaterThanEqual => .ok (.bool (b.sle a))
  | .sMod =>
    if b = 0 then .ub .divByZero
    else if a = BitVec.intMin w ∧ b = -1 then .ub .signedOverflow
    else .ok (mk (a.smod b))
  | .uMin => .ok (mk (if a.ule b then a else b))
  | .uMax => .ok (mk (if a.ule b then b else a))
  | .sMin => .ok (mk (if a.sle b then a else b))
  | .sMax => .ok (mk (if a.sle b then b else a))
  | _ => .ub .illTyped

/-- Shifts. The shift operand may have a different width from the base. -/
def shift {w : Nat} (mk : BitVec w → Scalar) (op : BinOp) (a : BitVec w) (s : Nat) : Res Scalar :=
  if s ≥ w then .ub .shiftOutOfRange
  else match op with
    | .shiftLeftLogical => .ok (mk (a <<< s))
    | .shiftRightLogical => .ok (mk (a >>> s))
    | .shiftRightArithmetic => .ok (mk (a.sshiftRight s))
    | _ => .ub .illTyped

def boolBin (op : BinOp) (a b : Bool) : Res Scalar := match op with
  | .logicalAnd => .ok (.bool (a && b))
  | .logicalOr => .ok (.bool (a || b))
  | .logicalEqual => .ok (.bool (a == b))
  | .logicalNotEqual => .ok (.bool (a != b))
  | _ => .ub .illTyped

def BinOp.isShift : BinOp → Bool
  | .shiftLeftLogical | .shiftRightLogical | .shiftRightArithmetic => true
  | _ => false

/-- A two-operand instruction on scalars. -/
def evalBin (op : BinOp) : Scalar → Scalar → Res Scalar
  | .poison, _ => .ub .taintedPoison
  | _, .poison => .ub .taintedPoison
  | .bool a, .bool b => boolBin op a b
  | .u32 a, .u32 b => if op.isShift then shift .u32 op a b.toNat else intBin .u32 op a b
  | .u64 a, .u64 b => if op.isShift then shift .u64 op a b.toNat else intBin .u64 op a b
  | .u64 a, .u32 b => if op.isShift then shift .u64 op a b.toNat else .ub .illTyped
  | .u32 a, .u64 b => if op.isShift then shift .u32 op a b.toNat else .ub .illTyped
  | _, _ => .ub .illTyped

def popCount {w : Nat} (a : BitVec w) : Nat := (List.range w).countP a.getLsbD

/-- Position of the first set bit among `bits`, or `-1`. -/
def firstBit (bits : List Nat) (a : BitVec 32) : BitVec 32 :=
  match bits.find? a.getLsbD with
  | some i => BitVec.ofNat 32 i
  | none => -1

/-- `count` bits starting at `offset`. -/
def fieldMask (w offset count : Nat) : BitVec w := BitVec.ofNat w (2 ^ count - 1) <<< offset

/-- `OpBitFieldInsert`. "The resulting value is undefined if Count or Offset or their sum is greater
than the number of bits in the result." -/
def evalBitFieldInsert : Scalar → Scalar → Scalar → Scalar → Res Scalar
  | .u32 base, .u32 ins, .u32 o, .u32 c =>
    if o.toNat + c.toNat ≤ 32 then
      let m := fieldMask 32 o.toNat c.toNat
      .ok (.u32 ((base &&& ~~~m) ||| ((ins <<< o.toNat) &&& m)))
    else .ok .poison
  | .poison, _, _, _ | _, .poison, _, _ | _, _, .poison, _ | _, _, _, .poison => .ub .taintedPoison
  | _, _, _, _ => .ub .illTyped

/-- `OpBitFieldUExtract` and `OpBitFieldSExtract`. An empty field is zero. -/
def evalBitFieldExtract (signed : Bool) : Scalar → Scalar → Scalar → Res Scalar
  | .u32 base, .u32 o, .u32 c =>
    if o.toNat + c.toNat ≤ 32 then
      let f := (base >>> o.toNat) &&& fieldMask 32 0 c.toNat
      let sign := c.toNat ≠ 0 ∧ f.getLsbD (c.toNat - 1) = true
      .ok (.u32 (if signed = true ∧ sign then f ||| ~~~fieldMask 32 0 c.toNat else f))
    else .ok .poison
  | .poison, _, _ | _, .poison, _ | _, _, .poison => .ub .taintedPoison
  | _, _, _ => .ub .illTyped

def evalUn (op : UnOp) : Scalar → Res Scalar
  | .poison => .ub .taintedPoison
  | .bool a => match op with
    | .logicalNot => .ok (.bool (!a))
    | _ => .ub .illTyped
  | .u32 a => match op with
    | .sNegate => .ok (.u32 (-a))
    | .not => .ok (.u32 (~~~a))
    | .bitCount => .ok (.u32 (BitVec.ofNat 32 (popCount a)))
    | .uConvert .u64 => .ok (.u64 (a.setWidth 64))
    | .sConvert .u64 => .ok (.u64 (a.signExtend 64))
    | .bitReverse => .ok (.u32 a.reverse)
    | .findILsb => .ok (.u32 (firstBit (List.range 32) a))
    | .findUMsb => .ok (.u32 (firstBit (List.range 32).reverse a))
    | .findSMsb => .ok (.u32 (firstBit (List.range 32).reverse (if a.msb then ~~~a else a)))
    | _ => .ub .illTyped
  | .u64 a => match op with
    | .sNegate => .ok (.u64 (-a))
    | .not => .ok (.u64 (~~~a))
    | .bitCount => .ok (.u32 (BitVec.ofNat 32 (popCount a)))
    | .uConvert .u32 | .sConvert .u32 => .ok (.u32 (a.setWidth 32))
    | .bitReverse => .ok (.u64 a.reverse)
    | _ => .ub .illTyped
  | .ptr _ => .ub .illTyped

/-- `OpUMulExtended`: member 0 is the low half of the full product, member 1 the high half. -/
def evalUMulExtended : Scalar → Scalar → Res Value
  | .poison, _ => .ub .taintedPoison
  | _, .poison => .ub .taintedPoison
  | .u32 a, .u32 b =>
    let p := a.setWidth 64 * b.setWidth 64
    .ok (.comp [.u32 (p.setWidth 32), .u32 ((p >>> 32).setWidth 32)])
  | .u64 a, .u64 b =>
    let p := a.setWidth 128 * b.setWidth 128
    .ok (.comp [.u64 (p.setWidth 64), .u64 ((p >>> 64).setWidth 64)])
  | _, _ => .ub .illTyped

/-- Componentwise lifting to vectors of equal length. -/
def zipRes (f : Scalar → Scalar → Res Scalar) : List Scalar → List Scalar → Res (List Scalar)
  | [], [] => .ok []
  | a :: as, b :: bs => do
    let c ← f a b
    let cs ← zipRes f as bs
    .ok (c :: cs)
  | _, _ => .ub .illTyped

def mapRes (f : Scalar → Res Scalar) : List Scalar → Res (List Scalar)
  | [] => .ok []
  | a :: as => do
    let c ← f a
    let cs ← mapRes f as
    .ok (c :: cs)

def Value.bin (op : BinOp) : Value → Value → Res Value
  | .scalar a, .scalar b => do .ok (.scalar (← evalBin op a b))
  | .comp as, .comp bs => do .ok (.comp (← zipRes (evalBin op) as bs))
  | _, _ => .ub .illTyped

def Value.un (op : UnOp) : Value → Res Value
  | .scalar a => do .ok (.scalar (← evalUn op a))
  | .comp as => do .ok (.comp (← mapRes (evalUn op) as))

/-- The two halves of `OpUMulExtended` recombine to the exact product. -/
theorem umulExtended_u32_exact (a b : BitVec 32) :
    ∃ lo hi, evalUMulExtended (.u32 a) (.u32 b) = .ok (.comp [.u32 lo, .u32 hi]) ∧
      hi.toNat = a.toNat * b.toNat / 2 ^ 32 ∧
      lo.toNat + 2 ^ 32 * hi.toNat = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
    omega
  refine ⟨_, _, rfl, ?_, ?_⟩ <;>
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      Nat.shiftRight_eq_div_pow] <;>
    rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
      Nat.mod_eq_of_lt (a := a.toNat * b.toNat) (by omega)] <;> omega

/-! ## Undefined behaviour is reported, never defaulted -/

theorem uDiv_zero (a : BitVec 32) : evalBin .uDiv (.u32 a) (.u32 0) = .ub .divByZero := by
  simp [evalBin, intBin, BinOp.isShift]

theorem uMod_zero (a : BitVec 64) : evalBin .uMod (.u64 a) (.u64 0) = .ub .divByZero := by
  simp [evalBin, intBin, BinOp.isShift]

theorem sDiv_overflow :
    evalBin .sDiv (.u32 (BitVec.intMin 32)) (.u32 (-1)) = .ub .signedOverflow := by decide

theorem shift_width (a : BitVec 32) (s : BitVec 32) (h : 32 ≤ s.toNat) :
    evalBin .shiftLeftLogical (.u32 a) (.u32 s) = .ub .shiftOutOfRange := by
  simp [evalBin, shift, BinOp.isShift, h]

theorem poison_consumed (op : BinOp) (s : Scalar) :
    evalBin op .poison s = .ub .taintedPoison ∧ evalBin op s .poison = .ub .taintedPoison := by
  constructor
  · rfl
  · cases s <;> rfl

theorem bitField_examples :
    evalBitFieldInsert (.u32 0xAABBCCDD) (.u32 0x11) (.u32 8) (.u32 8) = .ok (.u32 0xAABB11DD) ∧
    evalBitFieldInsert (.u32 7) (.u32 9) (.u32 0) (.u32 32) = .ok (.u32 9) ∧
    evalBitFieldExtract true (.u32 0xAABBCCDD) (.u32 8) (.u32 8) = .ok (.u32 0xFFFFFFCC) ∧
    evalBitFieldExtract false (.u32 0xAABBCCDD) (.u32 8) (.u32 8) = .ok (.u32 0xCC) ∧
    evalUn .findILsb (.u32 0x50) = .ok (.u32 4) ∧ evalUn .findUMsb (.u32 0x50) = .ok (.u32 6) ∧
    evalUn .findSMsb (.u32 (-1)) = .ok (.u32 (-1)) ∧ evalUn .bitReverse (.u32 1) = .ok (.u32 0x80000000) ∧
    evalBin .sMod (.u32 (-7)) (.u32 4) = .ok (.u32 1) := by decide +kernel

#leanspv_verify_axioms bitField_examples
#leanspv_verify_axioms umulExtended_u32_exact
#leanspv_verify_axioms uDiv_zero
#leanspv_verify_axioms uMod_zero
#leanspv_verify_axioms sDiv_overflow
#leanspv_verify_axioms shift_width
#leanspv_verify_axioms poison_consumed

end LeanSpv.Simt
