import LeanSpv.Simt.Value

/-!
# Arithmetic with undefined behaviour (`LeanSpv.Simt.AluUb`)

The integer, logical, comparison and conversion instructions of SPIR-V compute shaders on 8- to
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

/-- A shift whose operands may differ in width. -/
def evalShift (op : BinOp) : Scalar → Nat → Res Scalar
  | .u8 a, s => shift .u8 op a s
  | .u16 a, s => shift .u16 op a s
  | .u32 a, s => shift .u32 op a s
  | .u64 a, s => shift .u64 op a s
  | _, _ => .ub .illTyped

/-- A two-operand instruction on scalars. -/
def evalBin (op : BinOp) : Scalar → Scalar → Res Scalar
  | .poison, _ => .ub .taintedPoison
  | _, .poison => .ub .taintedPoison
  | .bool a, .bool b => boolBin op a b
  | .u32 a, .u32 b => if op.isShift then shift .u32 op a b.toNat else intBin .u32 op a b
  | .u64 a, .u64 b => if op.isShift then shift .u64 op a b.toNat else intBin .u64 op a b
  | .u8 a, .u8 b => if op.isShift then shift .u8 op a b.toNat else intBin .u8 op a b
  | .u16 a, .u16 b => if op.isShift then shift .u16 op a b.toNat else intBin .u16 op a b
  | a, .u8 s => if op.isShift then evalShift op a s.toNat else .ub .illTyped
  | a, .u16 s => if op.isShift then evalShift op a s.toNat else .ub .illTyped
  | a, .u32 s => if op.isShift then evalShift op a s.toNat else .ub .illTyped
  | a, .u64 s => if op.isShift then evalShift op a s.toNat else .ub .illTyped
  | _, _ => .ub .illTyped

def popCount {w : Nat} (a : BitVec w) : Nat := (List.range w).countP a.getLsbD

/-- Position of the first set bit among `bits`, or `-1`. -/
def firstBit (bits : List Nat) (a : BitVec 32) : BitVec 32 :=
  match bits.find? a.getLsbD with
  | some i => BitVec.ofNat 32 i
  | none => -1

/-- `count` bits starting at `offset`. -/
def fieldMask (w offset count : Nat) : BitVec w := BitVec.ofNat w (2 ^ count - 1) <<< offset

/-- `OpBitFieldInsert`. `Offset` and `Count` are integers of any width, "consumed as unsigned". "The resulting value is undefined if Count or Offset or their sum is greater
than the number of bits in the result." -/
def evalBitFieldInsert : Scalar → Scalar → Scalar → Scalar → Res Scalar
  | .u32 base, .u32 ins, o, c => do
    let o ← o.asIndex
    let c ← c.asIndex
    if o + c ≤ 32 then
      let m := fieldMask 32 o c
      .ok (.u32 ((base &&& ~~~m) ||| ((ins <<< o) &&& m)))
    else .ok .poison
  | .poison, _, _, _ | _, .poison, _, _ => .ub .taintedPoison
  | _, _, _, _ => .ub .illTyped

/-- `OpBitFieldUExtract` and `OpBitFieldSExtract`. An empty field is zero. -/
def evalBitFieldExtract (signed : Bool) : Scalar → Scalar → Scalar → Res Scalar
  | .u32 base, o, c => do
    let o ← o.asIndex
    let c ← c.asIndex
    if o + c ≤ 32 then
      let f := (base >>> o) &&& fieldMask 32 0 c
      let sign := c ≠ 0 ∧ f.getLsbD (c - 1) = true
      .ok (.u32 (if signed = true ∧ sign then f ||| ~~~fieldMask 32 0 c else f))
    else .ok .poison
  | .poison, _, _ => .ub .taintedPoison
  | _, _, _ => .ub .illTyped

/-- `OpUConvert` and `OpSConvert`, whose result must differ in width from the operand. -/
def convertInt {w : Nat} (signed : Bool) (a : BitVec w) (ty : ElemTy) : Res Scalar :=
  if ty.bits = w then .ub .illTyped
  else .ok (.ofCell ty (if signed then a.signExtend 64 else a.setWidth 64))

def evalUn (op : UnOp) : Scalar → Res Scalar
  | .poison => .ub .taintedPoison
  | .bool a => match op with
    | .logicalNot => .ok (.bool (!a))
    | _ => .ub .illTyped
  | .u8 a => match op with
    | .sNegate => .ok (.u8 (-a))
    | .not => .ok (.u8 (~~~a))
    | .bitCount => .ok (.u32 (BitVec.ofNat 32 (popCount a)))
    | .bitReverse => .ok (.u8 a.reverse)
    | .uConvert ty => convertInt false a ty
    | .sConvert ty => convertInt true a ty
    | _ => .ub .illTyped
  | .u16 a => match op with
    | .sNegate => .ok (.u16 (-a))
    | .not => .ok (.u16 (~~~a))
    | .bitCount => .ok (.u32 (BitVec.ofNat 32 (popCount a)))
    | .bitReverse => .ok (.u16 a.reverse)
    | .uConvert ty => convertInt false a ty
    | .sConvert ty => convertInt true a ty
    | _ => .ub .illTyped
  | .u32 a => match op with
    | .sNegate => .ok (.u32 (-a))
    | .not => .ok (.u32 (~~~a))
    | .bitCount => .ok (.u32 (BitVec.ofNat 32 (popCount a)))
    | .uConvert .u64 => .ok (.u64 (a.setWidth 64))
    | .sConvert .u64 => .ok (.u64 (a.signExtend 64))
    | .uConvert ty | .sConvert ty => convertInt false a ty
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
    | .uConvert ty | .sConvert ty => convertInt false a ty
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

/-! ## Two-member results -/

/-- Instructions other than `OpUMulExtended` that return a structure of two integers. -/
inductive WideOp where
  | iAddCarry | iSubBorrow | sMulExtended
  deriving DecidableEq, Repr, Inhabited

/-- Member 0 is the low-order part, member 1 the carry, the borrow or the high-order part. -/
def WideOp.eval {w : Nat} (op : WideOp) (a b : BitVec w) : BitVec w × BitVec w := match op with
  | .iAddCarry => (a + b, if 2 ^ w ≤ a.toNat + b.toNat then 1 else 0)
  | .iSubBorrow => (a - b, if a.toNat < b.toNat then 1 else 0)
  | .sMulExtended => (a * b, BitVec.ofInt w (a.toInt * b.toInt / 2 ^ w))

def evalWide (op : WideOp) : Scalar → Scalar → Res (Scalar × Scalar)
  | .poison, _ => .ub .taintedPoison
  | _, .poison => .ub .taintedPoison
  | .u8 a, .u8 b => .ok (.u8 (op.eval a b).1, .u8 (op.eval a b).2)
  | .u16 a, .u16 b => .ok (.u16 (op.eval a b).1, .u16 (op.eval a b).2)
  | .u32 a, .u32 b => .ok (.u32 (op.eval a b).1, .u32 (op.eval a b).2)
  | .u64 a, .u64 b => .ok (.u64 (op.eval a b).1, .u64 (op.eval a b).2)
  | _, _ => .ub .illTyped

/-- The first and the second members for each pair of components. -/
def wides (op : WideOp) : List Scalar → List Scalar → Res (List Scalar × List Scalar)
  | [], [] => .ok ([], [])
  | a :: as, b :: bs => do
    let r ← evalWide op a b
    let rs ← wides op as bs
    .ok (r.1 :: rs.1, r.2 :: rs.2)
  | _, _ => .ub .illTyped

/-- The structure is flat: the components of member 0, then those of member 1. -/
def Value.wide (op : WideOp) : Value → Value → Res Value
  | .scalar a, .scalar b => do
    let r ← evalWide op a b
    .ok (.comp [r.1, r.2])
  | .comp as, .comp bs => do
    let r ← wides op as bs
    .ok (.comp (r.1 ++ r.2))
  | _, _ => .ub .illTyped

/-- The two members recombine to the exact sum. -/
theorem iAddCarry_exact {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (WideOp.iAddCarry.eval a b).1.toNat + 2 ^ w * (WideOp.iAddCarry.eval a b).2.toNat =
      a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (1 : BitVec w).toNat = 1 := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp only [WideOp.eval, BitVec.toNat_add]
  split
  · rename_i h
    rw [h1, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rename_i h
    rw [Nat.mod_eq_of_lt (by omega)]; simp

/-- Member 0 minus the borrow is the exact difference. -/
theorem iSubBorrow_exact {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (WideOp.iSubBorrow.eval a b).1.toNat + b.toNat =
      a.toNat + 2 ^ w * (WideOp.iSubBorrow.eval a b).2.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (1 : BitVec w).toNat = 1 := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp only [WideOp.eval, BitVec.toNat_sub]
  split
  · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  · rename_i h
    rw [show 2 ^ w - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp; omega

/-! ## Reinterpreting bits -/

/-- The bytes of an integer, least significant first. -/
def Scalar.toBytes : Scalar → Res (List (BitVec 8))
  | .u8 v => .ok (leBytes 1 (v.setWidth 64))
  | .u16 v => .ok (leBytes 2 (v.setWidth 64))
  | .u32 v => .ok (leBytes 4 (v.setWidth 64))
  | .u64 v => .ok (leBytes 8 v)
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

def bytesOf : List Scalar → Res (List (BitVec 8))
  | [] => .ok []
  | x :: xs => do
    let b ← x.toBytes
    let bs ← bytesOf xs
    .ok (b ++ bs)

def scalarsOf : List ElemTy → List (BitVec 8) → Res (List Scalar)
  | [], [] => .ok []
  | [], _ :: _ => .ub .illTyped
  | ty :: tys, bs =>
    if ty.bytes ≤ bs.length then do
      let xs ← scalarsOf tys (bs.drop ty.bytes)
      .ok (.ofCell ty (ofLeBytes (bs.take ty.bytes)) :: xs)
    else .ub .illTyped

/-- `OpBitcast` to a scalar or vector with components `to`: "the first component occupies the
lowest-ordered bits". -/
def Value.bitcast (to : List ElemTy) (v : Value) : Res Value := do
  let bs ← bytesOf (match v with | .scalar s => [s] | .comp xs => xs)
  let xs ← scalarsOf to bs
  .ok (match xs with | [x] => .scalar x | xs => .comp xs)

/-! ## Vectors -/

/-- `OpVectorShuffle`: the component literal `0xFFFFFFFF` selects nothing, "and is undefined"; any
other must name a component. -/
def shuffleOf (all : List Scalar) : List UInt32 → Res (List Scalar)
  | [] => .ok []
  | k :: ks => do
    let x ← if k = 0xFFFFFFFF then .ok .poison else Res.ofOption .illTyped all[k.toNat]?
    let xs ← shuffleOf all ks
    .ok (x :: xs)

/-- Replace component `i`, which must exist. -/
def insertAt (r : UbReason) (xs : List Scalar) (i : Nat) (x : Scalar) : Res Value :=
  if i < xs.length then .ok (.comp (xs.set i x)) else .ub r

theorem bitcast_examples :
    Value.bitcast [.u32, .u32] (.scalar (.u64 0x1122334455667788)) =
      .ok (.comp [.u32 0x55667788, .u32 0x11223344]) ∧
    Value.bitcast [.u64] (.comp [.u32 0x55667788, .u32 0x11223344]) =
      .ok (.scalar (.u64 0x1122334455667788)) ∧
    Value.bitcast [.u64, .u64] (.comp [.u32 1, .u32 2, .u32 3, .u32 4]) =
      .ok (.comp [.u64 0x200000001, .u64 0x400000003]) ∧
    Value.bitcast [.u32, .u32, .u32, .u32] (.comp [.u64 0x200000001, .u64 0x400000003]) =
      .ok (.comp [.u32 1, .u32 2, .u32 3, .u32 4]) ∧
    Value.bitcast [.u8, .u8, .u8, .u8] (.scalar (.u32 0xAABBCCDD)) =
      .ok (.comp [.u8 0xDD, .u8 0xCC, .u8 0xBB, .u8 0xAA]) ∧
    -- the number of bits must agree
    Value.bitcast [.u32] (.scalar (.u64 5)) = .ub .illTyped ∧
    Value.bitcast [.u64] (.comp [.u32 1, .poison]) = .ub .taintedPoison := by decide +kernel

theorem wide_examples :
    Value.wide .iAddCarry (.scalar (.u32 0xFFFFFFFF)) (.scalar (.u32 2)) =
      .ok (.comp [.u32 1, .u32 1]) ∧
    Value.wide .iSubBorrow (.scalar (.u32 1)) (.scalar (.u32 2)) =
      .ok (.comp [.u32 0xFFFFFFFF, .u32 1]) ∧
    Value.wide .sMulExtended (.scalar (.u32 (-2))) (.scalar (.u32 3)) =
      .ok (.comp [.u32 (-6), .u32 (-1)]) ∧
    Value.wide .iAddCarry (.comp [.u32 0xFFFFFFFF, .u32 5]) (.comp [.u32 1, .u32 6]) =
      .ok (.comp [.u32 0, .u32 11, .u32 1, .u32 0]) := by decide +kernel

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

theorem narrow_examples :
    evalBin .iAdd (.u8 200) (.u8 100) = .ok (.u8 44) ∧
    evalUn (.uConvert .u32) (.u8 0xFF) = .ok (.u32 0xFF) ∧
    evalUn (.sConvert .u32) (.u8 0xFF) = .ok (.u32 0xFFFFFFFF) ∧
    evalUn (.uConvert .u16) (.u64 0x12345678) = .ok (.u16 0x5678) ∧
    evalUn (.uConvert .u8) (.u8 1) = .ub .illTyped ∧
    evalBin .shiftLeftLogical (.u16 1) (.u32 16) = .ub .shiftOutOfRange ∧
    evalBin .shiftLeftLogical (.u64 1) (.u32 40) = .ok (.u64 0x10000000000) := by decide +kernel

#leanspv_verify_axioms bitField_examples
#leanspv_verify_axioms narrow_examples
#leanspv_verify_axioms bitcast_examples
#leanspv_verify_axioms wide_examples
#leanspv_verify_axioms iAddCarry_exact
#leanspv_verify_axioms iSubBorrow_exact
#leanspv_verify_axioms umulExtended_u32_exact
#leanspv_verify_axioms uDiv_zero
#leanspv_verify_axioms uMod_zero
#leanspv_verify_axioms sDiv_overflow
#leanspv_verify_axioms shift_width
#leanspv_verify_axioms poison_consumed

end LeanSpv.Simt
