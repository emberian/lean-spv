import LeanSpv.Sbpf.Relation

/-!
# Code fragments of the lowering (`LeanSpv.Sbpf.Fragments`)

What the pieces of an instruction's code compute: the operation itself (`alu_sound`), byte swaps
(`be_sound`), the checked address of a memory access (`window_sound`), assignment to a register and
stopping with a fault. No fragment has undefined behaviour on any operand.
-/

namespace LeanSpv.Sbpf

set_option linter.unusedSimpArgs false

open LeanSpv.Core (Id)
open LeanSpv.Simt

/-! ## Evaluation of the instructions the compiler emits -/

section Eval
variable (a b : BitVec 64) (c d : BitVec 32) (x y : Bool)

theorem ev_iAdd : evalBin .iAdd (.u64 a) (.u64 b) = .ok (.u64 (a + b)) := rfl
theorem ev_iSub : evalBin .iSub (.u64 a) (.u64 b) = .ok (.u64 (a - b)) := rfl
theorem ev_iMul : evalBin .iMul (.u64 a) (.u64 b) = .ok (.u64 (a * b)) := rfl
theorem ev_and : evalBin .bitwiseAnd (.u64 a) (.u64 b) = .ok (.u64 (a &&& b)) := rfl
theorem ev_or : evalBin .bitwiseOr (.u64 a) (.u64 b) = .ok (.u64 (a ||| b)) := rfl
theorem ev_xor : evalBin .bitwiseXor (.u64 a) (.u64 b) = .ok (.u64 (a ^^^ b)) := rfl
theorem ev_eq : evalBin .iEqual (.u64 a) (.u64 b) = .ok (.bool (a == b)) := rfl
theorem ev_ne : evalBin .iNotEqual (.u64 a) (.u64 b) = .ok (.bool (a != b)) := rfl
theorem ev_ult : evalBin .uLessThan (.u64 a) (.u64 b) = .ok (.bool (a.ult b)) := rfl
theorem ev_ule : evalBin .uLessThanEqual (.u64 a) (.u64 b) = .ok (.bool (a.ule b)) := rfl
theorem ev_ugt : evalBin .uGreaterThan (.u64 a) (.u64 b) = .ok (.bool (b.ult a)) := rfl
theorem ev_uge : evalBin .uGreaterThanEqual (.u64 a) (.u64 b) = .ok (.bool (b.ule a)) := rfl
theorem ev_slt : evalBin .sLessThan (.u64 a) (.u64 b) = .ok (.bool (a.slt b)) := rfl
theorem ev_sle : evalBin .sLessThanEqual (.u64 a) (.u64 b) = .ok (.bool (a.sle b)) := rfl
theorem ev_sgt : evalBin .sGreaterThan (.u64 a) (.u64 b) = .ok (.bool (b.slt a)) := rfl
theorem ev_sge : evalBin .sGreaterThanEqual (.u64 a) (.u64 b) = .ok (.bool (b.sle a)) := rfl
theorem ev_iAdd' : evalBin .iAdd (.u32 c) (.u32 d) = .ok (.u32 (c + d)) := rfl
theorem ev_iSub' : evalBin .iSub (.u32 c) (.u32 d) = .ok (.u32 (c - d)) := rfl
theorem ev_iMul' : evalBin .iMul (.u32 c) (.u32 d) = .ok (.u32 (c * d)) := rfl
theorem ev_and' : evalBin .bitwiseAnd (.u32 c) (.u32 d) = .ok (.u32 (c &&& d)) := rfl
theorem ev_or' : evalBin .bitwiseOr (.u32 c) (.u32 d) = .ok (.u32 (c ||| d)) := rfl
theorem ev_xor' : evalBin .bitwiseXor (.u32 c) (.u32 d) = .ok (.u32 (c ^^^ d)) := rfl
theorem ev_eq' : evalBin .iEqual (.u32 c) (.u32 d) = .ok (.bool (c == d)) := rfl
theorem ev_land : evalBin .logicalAnd (.bool x) (.bool y) = .ok (.bool (x && y)) := rfl
theorem ev_lor : evalBin .logicalOr (.bool x) (.bool y) = .ok (.bool (x || y)) := rfl
theorem ev_lnot : evalUn .logicalNot (.bool x) = .ok (.bool (!x)) := rfl
theorem ev_neg : evalUn .sNegate (.u64 a) = .ok (.u64 (-a)) := rfl
theorem ev_neg' : evalUn .sNegate (.u32 c) = .ok (.u32 (-c)) := rfl
theorem ev_trunc : evalUn (.uConvert .u32) (.u64 a) = .ok (.u32 (a.setWidth 32)) := rfl
theorem ev_zext : evalUn (.uConvert .u64) (.u32 c) = .ok (.u64 (c.setWidth 64)) := rfl
theorem ev_sext : evalUn (.sConvert .u64) (.u32 c) = .ok (.u64 (c.signExtend 64)) := rfl

/-- A divisor replaced by 1 when it is 0 is never 0. -/
theorem ev_div : evalBin .uDiv (.u64 a) (.u64 (if b == 0#64 then 1#64 else b)) =
    .ok (.u64 (a / if b == 0#64 then 1#64 else b)) := by
  have : (if b == 0#64 then 1#64 else b) ≠ (0 : BitVec 64) := by
    split
    · decide
    · rename_i h; simpa using h
  simp only [evalBin, BinOp.isShift, intBin, this, Bool.false_eq_true, ite_false]
theorem ev_mod : evalBin .uMod (.u64 a) (.u64 (if b == 0#64 then 1#64 else b)) =
    .ok (.u64 (a % if b == 0#64 then 1#64 else b)) := by
  have : (if b == 0#64 then 1#64 else b) ≠ (0 : BitVec 64) := by
    split
    · decide
    · rename_i h; simpa using h
  simp only [evalBin, BinOp.isShift, intBin, this, Bool.false_eq_true, ite_false]
theorem ev_div' : evalBin .uDiv (.u32 c) (.u32 (if d == 0#32 then 1#32 else d)) =
    .ok (.u32 (c / if d == 0#32 then 1#32 else d)) := by
  have : (if d == 0#32 then 1#32 else d) ≠ (0 : BitVec 32) := by
    split
    · decide
    · rename_i h; simpa using h
  simp only [evalBin, BinOp.isShift, intBin, this, Bool.false_eq_true, ite_false]
theorem ev_mod' : evalBin .uMod (.u32 c) (.u32 (if d == 0#32 then 1#32 else d)) =
    .ok (.u32 (c % if d == 0#32 then 1#32 else d)) := by
  have : (if d == 0#32 then 1#32 else d) ≠ (0 : BitVec 32) := by
    split
    · decide
    · rename_i h; simpa using h
  simp only [evalBin, BinOp.isShift, intBin, this, Bool.false_eq_true, ite_false]

theorem mask_lt : ¬ 64 ≤ (b &&& 63#64).toNat := by
  have : (b &&& 63#64).toNat ≤ 63 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega
theorem mask_lt' : ¬ 32 ≤ (d &&& 31#32).toNat := by
  have : (d &&& 31#32).toNat ≤ 31 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega

/-- A masked shift amount is always in range. -/
theorem ev_shl : evalBin .shiftLeftLogical (.u64 a) (.u64 (b &&& 63#64)) =
    .ok (.u64 (a <<< (b &&& 63#64).toNat)) := by
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, mask_lt, ite_false]
theorem ev_shr : evalBin .shiftRightLogical (.u64 a) (.u64 (b &&& 63#64)) =
    .ok (.u64 (a >>> (b &&& 63#64).toNat)) := by
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, mask_lt, ite_false]
theorem ev_sar : evalBin .shiftRightArithmetic (.u64 a) (.u64 (b &&& 63#64)) =
    .ok (.u64 (a.sshiftRight (b &&& 63#64).toNat)) := by
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, mask_lt, ite_false]
theorem ev_shl' : evalBin .shiftLeftLogical (.u32 c) (.u32 (d &&& 31#32)) =
    .ok (.u32 (c <<< (d &&& 31#32).toNat)) := by
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, mask_lt', ite_false]
theorem ev_shr' : evalBin .shiftRightLogical (.u32 c) (.u32 (d &&& 31#32)) =
    .ok (.u32 (c >>> (d &&& 31#32).toNat)) := by
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, mask_lt', ite_false]
theorem ev_sar' : evalBin .shiftRightArithmetic (.u32 c) (.u32 (d &&& 31#32)) =
    .ok (.u32 (c.sshiftRight (d &&& 31#32).toNat)) := by
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, mask_lt', ite_false]

theorem ev_shr3 : evalBin .shiftRightLogical (.u64 a) (.u64 3#64) = .ok (.u64 (a >>> 3)) := rfl
theorem ev_shl5 : evalBin .shiftLeftLogical (.u32 c) (.u32 5#32) = .ok (.u32 (c <<< 5)) := rfl

theorem ite_u64 {p : Prop} [Decidable p] :
    (if p then Scalar.u64 a else .u64 b) = .u64 (if p then a else b) := by split <;> rfl
theorem ite_u32 {p : Prop} [Decidable p] :
    (if p then Scalar.u32 c else .u32 d) = .u32 (if p then c else d) := by split <;> rfl

end Eval

/-- The scalar of width `w` made from the low bits of `v`. -/
def narrow : SbpfWidth → BitVec 64 → Scalar
  | .w64, v => .u64 v
  | .w32, v => .u32 (v.setWidth 32)

/-- What `coreCode` computes: a division by zero gives a value nobody uses. -/
def coreVal {w : Nat} (op : SbpfAluOp) (a b : BitVec w) : BitVec w :=
  let m : BitVec w := BitVec.ofNat w (w - 1)
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / if b == BitVec.ofNat w 0 then BitVec.ofNat w 1 else b
  | .mod => a % if b == BitVec.ofNat w 0 then BitVec.ofNat w 1 else b
  | .or => a ||| b
  | .and => a &&& b
  | .lsh => a <<< (b &&& m).toNat
  | .rsh => a >>> (b &&& m).toNat
  | .arsh => a.sshiftRight (b &&& m).toNat
  | .xor => a ^^^ b
  | .mov => b
  | .neg => -a

def coreScalar : SbpfWidth → SbpfAluOp → BitVec 64 → BitVec 64 → Scalar
  | .w64, op, a, b => .u64 (coreVal op a b)
  | .w32, op, a, b => .u32 (coreVal op (a.setWidth 32) (b.setWidth 32))

def isZero : SbpfWidth → BitVec 64 → Bool
  | .w64, b => b == 0#64
  | .w32, b => b.setWidth 32 == 0#32

/-- The 64-bit result that `aluCode` computes. -/
def aluVal : SbpfWidth → SbpfAluOp → BitVec 64 → BitVec 64 → BitVec 64
  | .w64, op, a, b => coreVal op a b
  | .w32, op, a, b =>
    let r := coreVal op (a.setWidth 32) (b.setWidth 32)
    if op.signExtends then r.signExtend 64 else r.setWidth 64

theorem evalAlu_eq (w : SbpfWidth) (op : SbpfAluOp) (a b : BitVec 64) :
    evalAlu w op a b = if op.divides && isZero w b then none else some (aluVal w op a b) := by
  cases w <;> cases op <;>
    simp [evalAlu, evalAlu64, evalAlu32, aluVal, coreVal, SbpfAluOp.divides, SbpfAluOp.signExtends, isZero] <;>
    split <;> simp_all

/-! ## Constants -/

theorem fixed_mem {p : SbpfCfgProg} {c : Scalar} (h : c ∈ fixedConsts p) : c ∈ pool p :=
  List.mem_eraseDups.mpr (List.mem_append_left _ h)

/-- The constants every program has. -/
structure Consts (x : Ctx) : Prop where
  c0 : .u64 0#64 ∈ x.pool
  c1 : .u64 1#64 ∈ x.pool
  c2 : .u64 2#64 ∈ x.pool
  c3 : .u64 3#64 ∈ x.pool
  c7 : .u64 7#64 ∈ x.pool
  c14 : .u64 14#64 ∈ x.pool
  c63 : .u64 63#64 ∈ x.pool
  cff : .u64 255#64 ∈ x.pool
  cw : .u64 (BitVec.ofNat 64 x.prog.memWords) ∈ x.pool
  d0 : .u32 0#32 ∈ x.pool
  d1 : .u32 1#32 ∈ x.pool
  d5 : .u32 5#32 ∈ x.pool
  d31 : .u32 31#32 ∈ x.pool
  e1 : .u64 Status.outOfCu ∈ x.pool
  e2 : .u64 Status.divByZero ∈ x.pool
  e3 : .u64 Status.accessViolation ∈ x.pool
  dg : groupConst x.prog ∈ x.pool
  df : ∀ k, k < 14 → fieldConst k ∈ x.pool

theorem consts_ctx (p : SbpfCfgProg) : Consts (ctx p) := by
  have h : ∀ c ∈ [Scalar.u64 0, .u64 1, .u64 2, .u64 3, .u64 7, .u64 14, .u64 63, .u64 255,
      .u64 (BitVec.ofNat 64 p.memWords), .u32 0, .u32 1, .u32 5, .u32 31, groupConst p], c ∈ pool p :=
    fun c hc => fixed_mem (List.mem_append_left _ hc)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h0, h1, h2, h3, h7, h14, h63, hff, hw, d0, d1, d5, d31, dg⟩ := h
  exact ⟨h0, h1, h2, h3, h7, h14, h63, hff, hw, d0, d1, d5, d31, h1, h2, h3, dg, fun k hk =>
    fixed_mem (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))⟩

/-! ## Arithmetic -/

/-- `σ'` has the registers of `σ` except for the results `lo ≤ j < hi` of group `n`. -/
def Same (n lo hi : Nat) (σ σ' : LC) : Prop :=
  ∀ r : Id, (∀ j, lo ≤ j → j < hi → (r = tid n j) = False) → σ'.getS r = σ.getS r

theorem Same.old {x : Ctx} {n lo hi : Nat} {σ σ' : LC} (h : Same n lo hi σ σ') (hf : Fresh x n)
    (hi : hi ≤ 64) {r : Id} (hr : r.toNat < n) : σ'.getS r = σ.getS r :=
  h r fun _ _ hj => old_ne hf hr (by omega)

theorem Same.tid {n lo hi k : Nat} {σ σ' : LC} (h : Same n lo hi σ σ') (hk : k < lo ∨ hi ≤ k)
    (hi : hi ≤ 64) (hk' : k < 64) : σ'.getS (tid n k) = σ.getS (tid n k) :=
  h _ fun j _ _ => by rw [tid_eq hk' (by omega)]; exact eq_false (by omega)

section
variable {x : Ctx} {g u n : Nat} {s : SbpfState} {σ : LC} {q : Nat → Bool}

/-- `coreCode` computes `coreScalar`. -/
theorem core_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {w : SbpfWidth}
    {op : SbpfAluOp} {a b : Id} {A B : BitVec 64} (ha : σ.getS a = some (narrow w A))
    (hb : σ.getS b = some (narrow w B)) (ha' : ∀ j, 5 ≤ j → j < 9 → (a = tid n j) = False)
    (hb' : ∀ j, 5 ≤ j → j < 9 → (b = tid n j) = False) {P : LC → Prop}
    (hP : ∀ σ', Base x g u s σ' → Same n 5 9 σ σ' → σ'.getS (coreId n op b) = some (coreScalar w op A B) →
      (op.divides = true → σ'.getS (tid n 5) = some (.bool (isZero w B))) → P σ') :
    wp q (coreCode x n w op a b) P σ := by
  have k := h.const
  have kn := fun c (hm : c ∈ x.pool) j (hj : j < 64) => old_ne (j := j) hf (k_lt hf hm) hj
  have finish : ∀ {σ'}, wp q [] P σ' = P σ' := rfl
  cases w <;> cases op <;>
    simp only [coreCode, scalarOf, shiftMask, wp, run1, ha, hb, narrow, BitVec.ofNat_eq_ofNat, k _ hc.c0,
      k _ hc.c1, k _ hc.c63, k _ hc.d0, k _ hc.d1, k _ hc.d31, LC.getS_bind, ha', hb', kn _ hc.c1, kn _ hc.d1,
      ev_iAdd, ev_iSub, ev_iMul, ev_and, ev_or, ev_xor, ev_eq, ev_iAdd', ev_iSub', ev_iMul', ev_and',
      ev_or', ev_xor', ev_eq', ev_neg, ev_neg', ev_div, ev_mod, ev_div', ev_mod', ev_shl, ev_shr,
      ev_sar, ev_shl', ev_shr', ev_sar', ite_u64, ite_u32, tid_eq, ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff,
      Nat.reduceEqDiff, Option.some.injEq, exists_eq_left', reduceCtorEq]
  all_goals
    refine hP _ ?_ (fun r hr => ?_) ?_ ?_
    · repeat refine Base.bind ?_ hf (by decide) _
      exact h
    · simp only [LC.getS_bind, hr, ite_false, Nat.reduceLT, Nat.reduceLeDiff]
    · simp only [coreId, LC.getS_bind, ite_true, hb, narrow, coreScalar, coreVal, Nat.reduceSub]
    · simp only [SbpfAluOp.divides, LC.getS_bind, tid_eq, ite_true, ite_false, Nat.reduceLT,
        Nat.reduceEqDiff, isZero, reduceCtorEq, false_implies, implies_true, Bool.false_eq_true]

/-! ## Common pieces -/

theorem wp_loadVar (hf : Fresh x n) (h : Base x g u s σ) {k j : Nat} (hk : k < 14) (hj : j < 64)
    {P : LC → Prop} {a : Simt.Access} (hP : P (σ.bind (tid n j) (.u64 (s.field k)))) :
    wp q [.load (tid n j) (vid k) a] P σ := by
  simp only [wp, run1, h.var k hk, varPtr, h.vals k hk, Option.some.injEq, exists_eq_left']
  exact hP

theorem wp_assign (hf : Fresh x n) (h : Base x g u s σ) {go v old : Id} {d : SbpfReg} {b : Bool}
    {y : BitVec 64} (hg : σ.getS go = some (.bool b)) (hv : σ.getS v = some (.u64 y))
    (ho : σ.getS old = some (.u64 (s.regs d))) {P : LC → Prop}
    (hP : ∀ σ', Base x g u (if b then s.setReg d y else s) σ' → Same n 10 11 σ σ' → P σ') :
    wp q (assign n go d v old) P σ := by
  have hd : d.val < 14 := by omega
  have h' := h.bind hf (j := 10) (by decide) (.u64 (if b then y else s.regs d))
  simp only [assign, wp, run1, hg, hv, ho, Option.some.injEq, exists_eq_left', ite_u64, h'.var d hd,
    varPtr, LC.getS_bind, ite_true, LC.vals_bind, h.len, hd]
  refine hP _ (h'.setVal hd ?_ fun j hj => ?_) fun r hr => ?_
  · cases b
    · simp [field_reg]
    · simp [field_setReg]
  · cases b <;> simp [field_setReg, hj]
  · simp only [LC.getS_setVal, LC.getS_bind, hr 10 (by decide) (by decide), ite_false]

theorem wp_stopIf (hf : Fresh x n) (h : Base x g u s σ) {live bad : Id} {code : BitVec 64} {l z : Bool}
    (hl : σ.getS live = some (.bool l)) (hb : σ.getS bad = some (.bool z)) (hc : .u64 code ∈ x.pool)
    {P : LC → Prop}
    (hP : ∀ σ', Base x g u (if l && z then { s with status := code } else s) σ' →
      Same n 13 16 σ σ' → P σ') : wp q (stopIf x n live bad code) P σ := by
  have h1 := h.bind hf (j := 13) (by decide) (.bool (l && z))
  have h2 := h1.bind hf (j := 14) (by decide) (.u64 s.status)
  have h3 := h2.bind hf (j := 15) (by decide) (.u64 (if l && z then code else s.status))
  have hs : statusField < 14 := by decide
  have e : s.field statusField = s.status := field_statusField s
  simp only [stopIf, wp, run1, hl, hb, ev_land, Option.some.injEq, exists_eq_left', h.var _ hs, varPtr,
    LC.vals_bind, h.vals _ hs, e, h.const _ hc, LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff,
    ite_true, ite_false, ite_u64, old_ne hf (vid_lt hf hs), old_ne hf (k_lt hf hc), h.len, hs]
  refine hP _ (h3.setVal hs ?_ fun j hj => ?_) fun r hr => ?_
  · cases l && z <;> simp [field_status]
  · cases l && z <;> simp [field_status, hj]
  · simp only [LC.getS_setVal, LC.getS_bind, ite_false, hr 13, hr 14,
      hr 15, Nat.reduceLT, Nat.reduceLeDiff]

theorem srcId_ne (hf : Fresh x n) {src : SbpfSrc} (hm : ∀ c ∈ src.consts, c ∈ x.pool) {j : Nat}
    (hj : j < 64) (h1 : j ≠ 1) : (srcId x n src = tid n j) = False := by
  cases src with
  | reg r => rw [srcId, tid_eq (by decide) hj]; exact eq_false (Ne.symm h1)
  | imm v => exact old_ne hf (k_lt hf (hm _ (by simp [SbpfSrc.consts]))) hj

theorem wp_src (hf : Fresh x n) (h : Base x g u s σ) {src : SbpfSrc}
    (hm : ∀ c ∈ src.consts, c ∈ x.pool) {P : LC → Prop}
    (hP : ∀ σ', Base x g u s σ' → Same n 1 2 σ σ' →
      σ'.getS (srcId x n src) = some (.u64 (src.val s)) → P σ') : wp q (srcCode n src) P σ := by
  cases src with
  | reg r =>
    refine wp_loadVar hf h (by omega) (by decide) (hP _ (h.bind hf (by decide) _) (fun r hr => ?_) ?_)
    · simp only [LC.getS_bind, hr 1 (by decide) (by decide), ite_false]
    · simp only [srcId, LC.getS_bind, ite_true, field_reg, SbpfSrc.val]
  | imm v =>
    exact hP _ h (fun _ _ => rfl) (h.const _ (hm _ (by simp [SbpfSrc.consts])))

theorem alu_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {w : SbpfWidth} {op : SbpfAluOp}
    {y : Id} {A B : BitVec 64} (ha : σ.getS (tid n 0) = some (.u64 A)) (hb : σ.getS y = some (.u64 B))
    (hy : ∀ j, 2 ≤ j → j < 64 → (y = tid n j) = False) {P : LC → Prop}
    (hP : ∀ σ', Base x g u s σ' → Same n 2 10 σ σ' →
      σ'.getS (aluId n w op y) = some (.u64 (aluVal w op A B)) →
      (op.divides = true → σ'.getS (tid n 5) = some (.bool (isZero w B))) → P σ') :
    wp q (aluCode x n w op y) P σ := by
  cases w with
  | w64 =>
    refine core_sound hc hf h (w := .w64) ha hb
      (fun j h1 h2 => by rw [tid_eq (by decide) (by omega)]; exact eq_false (by omega))
      (fun j h1 h2 => hy j (by omega) (by omega)) fun σ' h1 h2 h3 h4 => ?_
    exact hP σ' h1 (fun r hr => h2 r fun j h1 h2 => hr j (by omega) (by omega)) h3 h4
  | w32 =>
    have h2 := (h.bind hf (j := 2) (by decide) (.u32 (A.setWidth 32))).bind hf (j := 3) (by decide)
      (.u32 (B.setWidth 32))
    rw [aluCode, wp_append]
    simp only [wp, run1, ha, hb, ev_trunc, Option.some.injEq, exists_eq_left', LC.getS_bind,
      hy 2 (by decide) (by decide), ite_false]
    rw [wp_append]
    refine core_sound hc hf h2 (w := .w32) (A := A) (B := B) ?_ ?_
      (fun j h1 h2 => by rw [tid_eq (by decide) (by omega)]; exact eq_false (by omega))
      (fun j h1 h2 => by rw [tid_eq (by decide) (by omega)]; exact eq_false (by omega))
      fun σ' h1 h2 h3 h4 => ?_
    · simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, narrow]
    · simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, narrow]
    · have e : evalUn (if op.signExtends then .sConvert .u64 else .uConvert .u64)
          (coreScalar .w32 op A B) = .ok (.u64 (aluVal .w32 op A B)) := by
        simp only [coreScalar, aluVal]; cases op.signExtends <;> rfl
      simp only [wp, run1, h3, e, Option.some.injEq, exists_eq_left']
      refine hP _ (h1.bind hf (by decide) _) (fun r hr => ?_) ?_ fun hd => ?_
      · simp only [LC.getS_bind, hr 9 (by decide) (by decide), ite_false]
        rw [h2 r fun j h1 h2 => hr j (by omega) (by omega)]
        simp only [LC.getS_bind, hr 2 (by decide) (by decide), hr 3 (by decide) (by decide), ite_false]
      · simp only [aluId, LC.getS_bind, ite_true]
      · simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_false, h4 hd]

/-! ## Byte swaps -/

theorem ev_shrN (a : BitVec 64) {m : Nat} (hm : m < 64) :
    evalBin .shiftRightLogical (.u64 a) (.u64 (BitVec.ofNat 64 m)) = .ok (.u64 (a >>> m)) := by
  have : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat]; omega
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, this, Nat.not_le.mpr hm, ite_false]

theorem ev_shlN (a : BitVec 64) {m : Nat} (hm : m < 64) :
    evalBin .shiftLeftLogical (.u64 a) (.u64 (BitVec.ofNat 64 m)) = .ok (.u64 (a <<< m)) := by
  have : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat]; omega
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, this, Nat.not_le.mpr hm, ite_false]

theorem be_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {bytes : Nat} (hb : bytes ≤ 8)
    (hm : ∀ k, k < bytes → .u64 (BitVec.ofNat 64 (8 * k)) ∈ x.pool) {A : BitVec 64}
    (ha : σ.getS (tid n 0) = some (.u64 A)) : ∀ m, m ≤ bytes →
    wp q ((List.range m).flatMap (beStep x n bytes)) (fun σ' => Base x g u s σ' ∧
      Same n 16 (4 * m + 16) σ σ' ∧ σ'.getS (beAcc x n m) =
        some (.u64 ((List.range m).foldl (fun acc k => acc ||| beTerm bytes A k) 0))) σ
  | 0, _ => ⟨h, fun _ _ => rfl, h.const _ hc.c0⟩
  | m + 1, hle => by
    rw [List.range_succ, List.flatMap_append, wp_append]
    refine wp_mono (fun σ₁ ⟨h1, h2, h3⟩ => ?_) (be_sound hc hf h hb hm ha m (by omega))
    have a0 : σ₁.getS (tid n 0) = some (.u64 A) := by
      rw [h2.tid (.inl (by decide)) (by omega) (by decide), ha]
    have t1 : ∀ i j, i < 20 → j < 20 → (tid n (4 * m + i) = tid n (4 * m + j)) = (i = j) := by
      intro i j hi hj
      rw [tid_eq (by omega) (by omega)]; apply propext; omega
    have acc : ∀ j, 16 ≤ j → j < 20 → (beAcc x n m = tid n (4 * m + j)) = False := by
      intro j h4 hj
      cases m with
      | zero => exact old_ne hf (k_lt hf hc.c0) (by omega)
      | succ m => rw [beAcc, tid_eq (by omega) (by omega)]; exact eq_false (by omega)
    have kn : ∀ c ∈ x.pool, ∀ j, j < 20 → (x.k c = tid n (4 * m + j)) = False :=
      fun c hc j hj => old_ne hf (k_lt hf hc) (by omega)
    have m1 := hm m (by omega)
    have m2 := hm (bytes - 1 - m) (by omega)
    have h64 : 8 * m < 64 := by omega
    have h64' : 8 * (bytes - 1 - m) < 64 := by omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, beStep, wp, run1, a0,
      h1.const _ m1, h1.const _ m2, h1.const _ hc.cff, h3, ev_shrN _ h64, ev_shlN _ h64', ev_and, ev_or,
      Option.some.injEq, exists_eq_left', LC.getS_bind, t1, acc, kn _ m1, kn _ m2, kn _ hc.cff,
      Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, ite_true, ite_false]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · repeat refine Base.bind ?_ hf (by omega) _
      exact h1
    · have e : ∀ j, 16 ≤ j → j < 20 → (r = tid n (4 * m + j)) = False :=
        fun j h1 h2 => hr _ (by omega) (by omega)
      simp only [LC.getS_bind, e, Nat.reduceLT, Nat.reduceLeDiff, ite_false]
      exact h2 r fun j h1 h2 => hr j h1 (by omega)
    · simp only [beAcc, LC.getS_bind, ite_true, List.foldl_append, List.foldl_cons, List.foldl_nil,
        beTerm]
      rfl

/-! ## Memory window -/

/-- The value of the field index that `windowAddr` selects. -/
theorem index_toNat {p : SbpfCfgProg} {b : BitVec 32} {sel : BitVec 64} {k : Nat} (hs : sel.toNat = k)
    (hb : b.toNat = slot p g u 0) (hk : slot p g u k < 2 ^ 32) :
    (b + sel.setWidth 32 <<< 5).toNat = slot p g u k := by
  have e : slot p g u k = slot p g u 0 + k * 32 := by simp only [slot]; omega
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hs, hb, Nat.shiftLeft_eq]
  omega

theorem windowOffset_add (p : SbpfCfgProg) (a : BitVec 64) (off : BitVec 16) :
    a + windowOffset p off = a + off.signExtend 64 - p.memBase := by
  rw [windowOffset, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- Which field an address selects: the word it lies in, or field 0. -/
def selField (p : SbpfCfgProg) (w : SbpfSize) (go : Bool) (addr : BitVec 64) : Nat :=
  if go then (match wordAt p w addr with | some i => memField + i | none => 0) else 0

theorem rel_and_seven (r : BitVec 64) : (r &&& 7#64).toNat = r.toNat % 8 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod r.toNat 3

theorem SbpfSize.bytes_pos (w : SbpfSize) : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide

theorem window_ok {p : SbpfCfgProg} (hw : p.memWords < 2 ^ 64) (w : SbpfSize) (addr : BitVec 64) :
    ((addr - p.memBase &&& 7#64).ule w.slack &&
      ((addr - p.memBase) >>> 3).ult (BitVec.ofNat 64 p.memWords)) = (wordAt p w addr).isSome := by
  have h1 : ((addr - p.memBase) >>> 3).toNat = (addr - p.memBase).toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : ((addr - p.memBase) >>> 3).ult (BitVec.ofNat 64 p.memWords) =
      decide ((addr - p.memBase).toNat / 8 < p.memWords) := by
    rw [BitVec.ult, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have h3 : (addr - p.memBase &&& 7#64).ule w.slack = decide ((addr - p.memBase).toNat % 8 + w.bytes ≤ 8) := by
    have := w.bytes_pos
    rw [BitVec.ule, rel_and_seven, SbpfSize.slack, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 - w.bytes < 2 ^ 64 by omega)]
    exact decide_eq_decide.mpr (by omega)
  rw [h2, h3]
  unfold wordAt
  simp only
  split <;> rename_i h <;> simpa using h

theorem window_sel {p : SbpfCfgProg} {w : SbpfSize} {go : Bool} {addr : BitVec 64}
    (hgo : go = true → (wordAt p w addr).isSome = true) :
    (if go = true then (addr - p.memBase) >>> 3 + 14#64 else 0#64).toNat = selField p w go addr := by
  cases go with
  | false => rfl
  | true =>
    have h := hgo rfl
    have h1 : ((addr - p.memBase) >>> 3).toNat = (addr - p.memBase).toNat / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (addr - p.memBase).isLt
    unfold wordAt at h
    simp only at h
    split at h
    · rename_i hc
      simp only [selField, ite_true, wordAt, hc, and_self, memField]
      rw [BitVec.toNat_add, h1]
      simp only [BitVec.toNat_ofNat]
      omega
    · cases h

theorem selField_lt (p : SbpfCfgProg) (w : SbpfSize) (go : Bool) (addr : BitVec 64) : selField p w go addr < p.fields := by
  unfold selField wordAt
  simp only [SbpfCfgProg.fields, memField]
  split
  · split
    · rename_i h
      split at h
      · cases h; omega
      · cases h
    · omega
  · omega

theorem window_sound (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Base x g u s σ) {live : Id} {l : Bool}
    (hl : σ.getS live = some (.bool l)) (hl' : live.toNat < n) {w : SbpfSize} {b : SbpfReg} {off : BitVec 16}
    (hm : .u64 (windowOffset x.prog off) ∈ x.pool) (hm' : .u64 w.slack ∈ x.pool) {P : LC → Prop}
    (hP : ∀ σ' v, let ok := (wordAt x.prog w (s.regs b + off.signExtend 64)).isSome
      let k := selField x.prog w (l && ok) (s.regs b + off.signExtend 64)
      Base x g u s σ' → Same n 20 36 σ σ' →
      σ'.getS (tid n 22) = some (.u64 (s.regs b + off.signExtend 64 - x.prog.memBase &&& 7#64)) → σ'.getS (tid n 26) = some (.bool ok) →
      σ'.getS (tid n 27) = some (.bool (l && ok)) →
      σ'.getS (tid n 33) = some (.ptr ⟨.storageBuffer, 0, 8 * slot x.prog g u k, .u64⟩) →
      σ'.getS (tid n 34) = some (.u64 v) → σ'.cells[slot x.prog g u k]? = some (some v) →
      σ'.getS (tid n 35) = some (.bool (!ok)) → P σ') :
    wp (owns x.prog g u) (windowCode x n live w b off) P σ := by
  have hmw : x.prog.memWords < 2 ^ 64 := by
    have : x.prog.fields ≤ (g + 1) * x.prog.fields := Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
    have : x.prog.memWords ≤ x.prog.fields := by simp only [SbpfCfgProg.fields]; omega
    omega
  obtain ⟨bv, hb, hb'⟩ := h.base
  have hbase : idBase.toNat < n := small_lt hf (by decide)
  have hssbo : idSsbo.toNat < n := small_lt hf (by decide)
  have hreg : b.val < 14 := by omega
  have o := fun {r : Id} (hr : r.toNat < n) {j : Nat} (hj : j < 64) => old_ne (j := j) hf hr hj
  rw [windowCode, wp_append]
  simp only [windowAddr, wp, run1, h.var _ hreg, varPtr, h.vals _ hreg, Option.some.injEq, exists_eq_left',
    LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, h.const _ hm,
    h.const _ hc.c0, h.const _ hc.c3, h.const _ hc.c7, h.const _ hc.c14, h.const _ hc.cw, h.const _ hc.d5,
    h.const _ hm', o (k_lt hf hm'), o (k_lt hf hm), o (k_lt hf hc.c0), o (k_lt hf hc.c3), o (k_lt hf hc.c7), o (k_lt hf hc.c14),
    o (k_lt hf hc.cw), o (k_lt hf hc.d5), o hl', o hbase, o hssbo, hl, hb, h.ssbo, ev_iAdd, ev_and, ev_ule,
    ev_shr3, ev_ult, ev_land, ev_lnot, ite_u64, ev_trunc, ev_shl5, ev_iAdd', field_reg,
    windowOffset_add, window_ok hmw]
  have hk := selField_lt x.prog w (l && (wordAt x.prog w (s.regs b + off.signExtend 64)).isSome)
    (s.regs b + off.signExtend 64)
  have hsel := window_sel (p := x.prog) (w := w)
    (go := l && (wordAt x.prog w (s.regs b + off.signExtend 64)).isSome)
    (addr := s.regs b + off.signExtend 64) (by simp)
  have hidx := index_toNat (g := g) (u := u) hsel hb' (Nat.lt_of_lt_of_le (slot_lt hu hk) hg)
  obtain ⟨v, hv⟩ := h.own _ hk
  simp only [ElemTy.bytes, hidx, Nat.zero_add, Nat.mul_mod_right, Nat.mul_div_right _ (Nat.succ_pos 7),
    Nat.reduceLT, Nat.mul_div_cancel_left, owns_slot hu hk, and_self, ite_true, LC.cells_bind, hv,
    Option.some.injEq, exists_eq_left']
  refine hP _ v ?_ (fun r hr => ?_) ?_ ?_ ?_ ?_ ?_ hv ?_
  · repeat refine Base.bind ?_ hf (by decide) _
    exact h
  · simp only [LC.getS_bind, hr, Nat.reduceLT, Nat.reduceLeDiff, ite_false]
  all_goals simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]

/-! ## Parts of a word -/

/-- What `getCode` computes: a whole word is taken as it is. -/
def getVal (w : SbpfSize) (r m : BitVec 64) : BitVec 64 := match w with
  | .u64 => m
  | w => w.get (8 * (r.toNat % 8)) m

def putVal (w : SbpfSize) (r m v : BitVec 64) : BitVec 64 := match w with
  | .u64 => v
  | w => w.put (8 * (r.toNat % 8)) m v

theorem getVal_eq {w : SbpfSize} {r m : BitVec 64} (h : r.toNat % 8 + w.bytes ≤ 8) : getVal w r m = w.get (8 * (r.toNat % 8)) m := by
  cases w with
  | u64 =>
    have : r.toNat % 8 = 0 := by simp only [SbpfSize.bytes] at h; omega
    rw [this]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [getVal, SbpfSize.get, BitVec.getLsbD_and, SbpfSize.getLsbD_mask, SbpfSize.bytes, BitVec.getLsbD_ushiftRight]
    simp [hj, show 8 * SbpfSize.u64.bytes = 64 from rfl]
  | _ => rfl

theorem putVal_eq {w : SbpfSize} {r m v : BitVec 64} (h : r.toNat % 8 + w.bytes ≤ 8) :
    putVal w r m v = w.put (8 * (r.toNat % 8)) m v := by
  cases w with
  | u64 =>
    have : r.toNat % 8 = 0 := by simp only [SbpfSize.bytes] at h; omega
    rw [this]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [putVal, SbpfSize.put, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      SbpfSize.getLsbD_mask, SbpfSize.bytes]
    simp [hj]
  | _ => rfl

/-- Flipping the bits under the mask in which two words differ replaces them. -/
theorem put_xor (w : SbpfSize) {b : Nat} (m v : BitVec 64) :
    m ^^^ ((m ^^^ (v <<< b)) &&& (w.mask <<< b)) = w.put b m v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [SbpfSize.put, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hj,
    decide_true, Bool.true_and]
  cases m.getLsbD j <;> cases (decide (j < b)) <;> cases v.getLsbD (j - b) <;> cases w.mask.getLsbD (j - b) <;> rfl

/-- The shift amount of an access: eight times its first byte. -/
theorem amount_toNat (r : BitVec 64) : ((r &&& 7#64) <<< 3).toNat = 8 * (r.toNat % 8) := by
  rw [BitVec.toNat_shiftLeft, rel_and_seven, Nat.shiftLeft_eq]; omega

theorem ev_shl3 (a : BitVec 64) : evalBin .shiftLeftLogical (.u64 a) (.u64 3#64) = .ok (.u64 (a <<< 3)) := rfl

theorem ev_shrA (a r : BitVec 64) : evalBin .shiftRightLogical (.u64 a) (.u64 ((r &&& 7#64) <<< 3)) =
    .ok (.u64 (a >>> (8 * (r.toNat % 8)))) := by
  have : ¬ 64 ≤ 8 * (r.toNat % 8) := by omega
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, amount_toNat, this, ite_false]

theorem ev_shlA (a r : BitVec 64) : evalBin .shiftLeftLogical (.u64 a) (.u64 ((r &&& 7#64) <<< 3)) =
    .ok (.u64 (a <<< (8 * (r.toNat % 8)))) := by
  have : ¬ 64 ≤ 8 * (r.toNat % 8) := by omega
  simp only [evalBin, BinOp.isShift, shift, ite_true, ge_iff_le, amount_toNat, this, ite_false]

theorem get_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {w : SbpfSize} (hm : .u64 w.mask ∈ x.pool) {r m : BitVec 64}
    (hr : σ.getS (tid n 22) = some (.u64 (r &&& 7#64))) (hv : σ.getS (tid n 34) = some (.u64 m)) {P : LC → Prop}
    (hP : ∀ σ', Base x g u s σ' → Same n 36 42 σ σ' → σ'.getS (getId n w) = some (.u64 (getVal w r m)) → P σ') :
    wp q (getCode x n w) P σ := by
  have narrow : ∀ w : SbpfSize, .u64 w.mask ∈ x.pool →
      (∀ σ', Base x g u s σ' → Same n 36 42 σ σ' → σ'.getS (tid n 38) = some (.u64 (w.get (8 * (r.toNat % 8)) m)) → P σ') →
      wp q [.bin (tid n 36) .shiftLeftLogical (tid n 22) (x.k (.u64 3#64)), .bin (tid n 37) .shiftRightLogical (tid n 34) (tid n 36),
        .bin (tid n 38) .bitwiseAnd (tid n 37) (x.k (.u64 w.mask))] P σ := by
    intro w hm hP
    simp only [wp, run1, hr, hv, h.const _ hc.c3, h.const _ hm, ev_shl3, ev_shrA, ev_and, Option.some.injEq, exists_eq_left',
      LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, old_ne hf (k_lt hf hm)]
    refine hP _ ?_ (fun r hr => ?_) ?_
    · repeat refine Base.bind ?_ hf (by decide) _
      exact h
    · simp only [LC.getS_bind, hr, Nat.reduceLT, Nat.reduceLeDiff, ite_false]
    · simp only [LC.getS_bind, ite_true, SbpfSize.get]
  cases w with
  | u64 => exact hP _ h (fun _ _ => rfl) hv
  | u8 | u16 | u32 => exact narrow _ hm hP

theorem put_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {w : SbpfSize} (hm : .u64 w.mask ∈ x.pool) {r m y : BitVec 64}
    {v : Id} (hr : σ.getS (tid n 22) = some (.u64 (r &&& 7#64))) (hv : σ.getS (tid n 34) = some (.u64 m)) (hy : σ.getS v = some (.u64 y))
    (hv' : ∀ j, 36 ≤ j → j < 42 → (v = tid n j) = False) {P : LC → Prop}
    (hP : ∀ σ', Base x g u s σ' → Same n 36 42 σ σ' → σ'.getS (putId n v w) = some (.u64 (putVal w r m y)) → P σ') :
    wp q (putCode x n v w) P σ := by
  have narrow : ∀ w : SbpfSize, .u64 w.mask ∈ x.pool →
      (∀ σ', Base x g u s σ' → Same n 36 42 σ σ' → σ'.getS (tid n 41) = some (.u64 (w.put (8 * (r.toNat % 8)) m y)) → P σ') →
      wp q [.bin (tid n 36) .shiftLeftLogical (tid n 22) (x.k (.u64 3#64)), .bin (tid n 37) .shiftLeftLogical (x.k (.u64 w.mask)) (tid n 36),
        .bin (tid n 38) .shiftLeftLogical v (tid n 36), .bin (tid n 39) .bitwiseXor (tid n 34) (tid n 38),
        .bin (tid n 40) .bitwiseAnd (tid n 39) (tid n 37), .bin (tid n 41) .bitwiseXor (tid n 34) (tid n 40)] P σ := by
    intro w hm hP
    simp only [wp, run1, hr, hv, hy, h.const _ hc.c3, h.const _ hm, ev_shl3, ev_shlA, ev_and, ev_xor, Option.some.injEq, exists_eq_left',
      LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, ite_true, ite_false, old_ne hf (k_lt hf hm), hv']
    refine hP _ ?_ (fun r hr => ?_) ?_
    · repeat refine Base.bind ?_ hf (by decide) _
      exact h
    · simp only [LC.getS_bind, hr, Nat.reduceLT, Nat.reduceLeDiff, ite_false]
    · simp only [LC.getS_bind, ite_true, put_xor]
  cases w with
  | u64 => exact hP _ h (fun _ _ => rfl) hy
  | u8 | u16 | u32 => exact narrow _ hm hP

/-- A field of the record, by its number. -/
theorem fieldCode_sound (hf : Fresh x n) (hu : u < 32) (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Base x g u s σ) {k : Nat}
    (hk : k < x.prog.fields) (hk' : 14 ≤ k) (hm : fieldConst k ∈ x.pool) {P : LC → Prop}
    (hP : ∀ σ', Base x g u s σ' → Same n 32 35 σ σ' → σ'.getS (tid n 33) = some (.ptr ⟨.storageBuffer, 0, 8 * slot x.prog g u k, .u64⟩) →
      σ'.getS (tid n 34) = some (.u64 (s.field k)) → P σ') : wp (owns x.prog g u) (fieldCode x n k) P σ := by
  obtain ⟨bv, hb, hb'⟩ := h.base
  have hs := slot_lt (p := x.prog) (g := g) hu hk
  have hidx : (bv + BitVec.ofNat 32 (k * 32)).toNat = slot x.prog g u k := by
    have e : slot x.prog g u k = slot x.prog g u 0 + k * 32 := by simp only [slot]; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb']; omega
  have hc : σ.getS (x.k (fieldConst k)) = some (.u32 (BitVec.ofNat 32 (k * 32))) := h.const _ hm
  simp only [fieldCode, fieldAddr, List.cons_append, List.nil_append, wp, run1, hb, hc, ev_iAdd', Option.some.injEq, exists_eq_left', LC.getS_bind, ite_true,
    old_ne hf (small_lt (r := idSsbo) hf (by decide)), Nat.reduceLT, ite_false, h.ssbo, ElemTy.bytes, hidx, Nat.zero_add,
    Nat.mul_mod_right, Nat.mul_div_right _ (Nat.succ_pos 7), Nat.mul_div_cancel_left, owns_slot hu hk, and_self, LC.cells_bind,
    h.mem k hk' hk]
  refine hP _ ?_ (fun r hr => ?_) ?_ ?_
  · repeat refine Base.bind ?_ hf (by decide) _
    exact h
  · simp only [LC.getS_bind, hr, Nat.reduceLT, Nat.reduceLeDiff, ite_false]
  all_goals simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]

theorem Rel.mk' (hf : Fresh x n) {s : SbpfState} {σ : LC} {live : Id} (h : Base x g u s σ)
    (hl : σ.getS live = some (.bool (decide (s.status = 0)))) (ho : live.toNat < n ∨ ∃ j, j < 64 ∧ live = tid n j) :
    Rel x g u (n + stride) live s σ := by
  refine ⟨h, ?_, hl⟩
  rcases ho with ho | ⟨j, hj, rfl⟩
  · simp only [stride]; omega
  · rw [tid_toNat hf hj]; simp only [stride]; omega

end

end LeanSpv.Sbpf
