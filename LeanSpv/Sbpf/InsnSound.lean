import LeanSpv.Sbpf.Fragments

/-!
# The code of each instruction does what the instruction does (`LeanSpv.Sbpf.InsnSound`)

`insn_sound`: from a lane that represents `s`, the code of instruction `i` runs, without undefined
behaviour and within the lane's own record, to a lane that represents `stepInsn p s i`.
-/

namespace LeanSpv.Sbpf

set_option linter.unusedSimpArgs false

open LeanSpv.Core (Id)
open LeanSpv.Simt

section
variable {x : Ctx} {g u n : Nat} {s : SbpfState} {σ : LC} {q : Nat → Bool}

/-! ## Whole instructions -/

theorem step_alu {p : SbpfCfgProg} {s : SbpfState} {w : SbpfWidth} {op : SbpfAluOp} {d : SbpfReg}
    {src : SbpfSrc} (hd : op.divides = false) :
    stepInsn p s (.alu w op d src) =
      if decide (s.status = 0) then s.setReg d (aluVal w op (s.regs d) (src.val s)) else s := by
  simp only [stepInsn, evalAlu_eq, hd, Bool.false_and]
  by_cases h : s.status = 0 <;> simp [h]

theorem step_div {p : SbpfCfgProg} {s : SbpfState} {w : SbpfWidth} {op : SbpfAluOp} {d : SbpfReg}
    {src : SbpfSrc} (hd : op.divides = true) :
    let l := decide (s.status = 0)
    let z := isZero w (src.val s)
    let s₁ := if l && !z then s.setReg d (aluVal w op (s.regs d) (src.val s)) else s
    stepInsn p s (.alu w op d src) = if l && z then { s₁ with status := Status.divByZero } else s₁ := by
  simp only [stepInsn, evalAlu_eq, hd, Bool.true_and]
  by_cases h : s.status = 0 <;> cases isZero w (src.val s) <;> simp [h]

theorem wordAt_fits {p : SbpfCfgProg} {w : SbpfSize} {a : BitVec 64} {i : Nat} (h : wordAt p w a = some i) :
    (a - p.memBase).toNat % 8 + w.bytes ≤ 8 := by
  unfold wordAt at h
  simp only at h
  split at h
  · rename_i h'; exact h'.1
  · cases h

theorem step_load {p : SbpfCfgProg} {s : SbpfState} {w : SbpfSize} {d b : SbpfReg} {off : BitVec 16} :
    let l := decide (s.status = 0)
    let a := s.regs b + off.signExtend 64
    let ok := (wordAt p w a).isSome
    let s₁ := if l && ok then s.setReg d (getVal w (a - p.memBase) (s.field (selField p w (l && ok) a))) else s
    stepInsn p s (.load w d b off) =
      if l && !ok then { s₁ with status := Status.accessViolation } else s₁ := by
  simp only [stepInsn]
  by_cases h : s.status = 0 <;>
    cases hw : wordAt p w (s.regs b + off.signExtend 64) <;>
    simp only [h, hw, selField, field_mem, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      decide_true, decide_false, Option.isSome_some, Option.isSome_none, Bool.and_true, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true]
  rw [getVal_eq (wordAt_fits hw)]; rfl

/-- The effect of a store on the window, if the word at `a` becomes `v`. -/
def storeState (p : SbpfCfgProg) (w : SbpfSize) (s : SbpfState) (go : Bool) (a v : BitVec 64) : SbpfState :=
  if go then (match wordAt p w a with | some i => s.setMem i v | none => s) else s

theorem store_field {p : SbpfCfgProg} {w : SbpfSize} {s : SbpfState} {go : Bool} {a v v' : BitVec 64}
    (hgo : go = true → (wordAt p w a).isSome = true) (h : 14 ≤ selField p w go a) :
    (storeState p w s go a v).field (selField p w go a) = if go = true then v else v' := by
  cases go with
  | false => simp [selField] at h
  | true =>
    obtain ⟨i, hw⟩ := Option.isSome_iff_exists.mp (hgo rfl)
    simp [selField, storeState, hw, field_setMem]

theorem store_others {p : SbpfCfgProg} {w : SbpfSize} {s : SbpfState} {go : Bool} {a v : BitVec 64} (j : Nat)
    (h : j ≠ selField p w go a ∨ j < 14) : (storeState p w s go a v).field j = s.field j := by
  cases go with
  | false => rfl
  | true =>
    cases hw : wordAt p w a with
    | none => simp [storeState, hw]
    | some i =>
      have : j ≠ memField + i := by
        rcases h with h | h
        · simpa [selField, hw] using h
        · simp only [memField]; omega
      simp [storeState, hw, field_setMem, this]

theorem step_store {p : SbpfCfgProg} {s : SbpfState} {w : SbpfSize} {b : SbpfReg} {off : BitVec 16} {src : SbpfSrc} :
    let l := decide (s.status = 0)
    let a := s.regs b + off.signExtend 64
    let ok := (wordAt p w a).isSome
    let s₁ := storeState p w s (l && ok) a (putVal w (a - p.memBase) (s.field (selField p w (l && ok) a)) (src.val s))
    stepInsn p s (.store w b off src) =
      if l && !ok then { s₁ with status := Status.accessViolation } else s₁ := by
  simp only [stepInsn, storeState]
  by_cases h : s.status = 0 <;>
    cases hw : wordAt p w (s.regs b + off.signExtend 64) <;>
    simp only [h, hw, selField, field_mem, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      decide_true, decide_false, Option.isSome_some, Option.isSome_none, Bool.and_true, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true]
  rw [putVal_eq (wordAt_fits hw)]; rfl

theorem setReg_status (s : SbpfState) (b : Bool) (d : SbpfReg) (v : BitVec 64) :
    (if b then s.setReg d v else s).status = s.status := by cases b <;> rfl

theorem storeState_status (p : SbpfCfgProg) (w : SbpfSize) (s : SbpfState) (go : Bool) (a v : BitVec 64) :
    (storeState p w s go a v).status = s.status := by
  unfold storeState; split
  · split <;> rfl
  · rfl

/-- The status after `stopIf`, as a Boolean. -/
theorem live_stop {s s₁ : SbpfState} {code : BitVec 64} (hc : code ≠ 0) (hs : s₁.status = s.status)
    (z : Bool) :
    decide ((if decide (s.status = 0) && z then { s₁ with status := code } else s₁).status = 0) =
      (decide (s.status = 0) && !z) := by
  by_cases h : s.status = 0 <;> cases z <;>
    simp only [h, hs, hc, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false]

theorem insn_sound (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) {live : Id} (h : Rel x g u n live s σ) {i : SbpfInsn}
    (hm : ∀ c ∈ i.consts x.prog, c ∈ x.pool) :
    wp (owns x.prog g u) (insnCode x n live i)
      (Rel x g u (n + stride) (liveAfter n live i) (stepInsn x.prog s i)) σ := by
  obtain ⟨hb, ho, hl⟩ := h
  have keep : ∀ {lo hi : Nat} {σ₁ σ₂ : LC}, Same n lo hi σ₁ σ₂ → hi ≤ 64 → σ₂.getS live = σ₁.getS live :=
    fun h h' => h.old hf h' ho
  have loadOld : ∀ {s₁ : SbpfState} {σ₁ : LC} {d : SbpfReg} {P : LC → Prop}, Base x g u s₁ σ₁ →
      (∀ σ₂, Base x g u s₁ σ₂ → Same n 0 1 σ₁ σ₂ → σ₂.getS (tid n 0) = some (.u64 (s₁.regs d)) → P σ₂) →
      wp (owns x.prog g u) [.load (tid n 0) (vid d) {}] P σ₁ := by
    intro s₁ σ₁ d P h1 hP
    refine wp_loadVar hf h1 (by omega) (by decide) (hP _ (h1.bind hf (by decide) _) (fun r hr => ?_) ?_)
    · simp only [LC.getS_bind, hr 0 (by decide) (by decide), ite_false]
    · simp only [LC.getS_bind, ite_true, field_reg]
  cases i with
  | alu w op d src =>
    simp only [insnCode, wp_append]
    refine loadOld hb fun σ₁ h1 k1 v1 => ?_
    rw [wp_append]
    refine wp_src hf h1 hm fun σ₂ h2 k2 v2 => ?_
    rw [wp_append]
    refine alu_sound hc hf h2 (A := s.regs d) (B := src.val s)
      ((k2.tid (.inl (by decide)) (by decide) (by decide)).trans v1) v2
      (fun j h1 h2 => srcId_ne hf hm h2 (by omega)) fun σ₃ h3 k3 v3 z3 => ?_
    have l3 : σ₃.getS live = some (.bool (decide (s.status = 0))) := by
      rw [keep k3 (by decide), keep k2 (by decide), keep k1 (by decide), hl]
    have a3 : σ₃.getS (tid n 0) = some (.u64 (s.regs d)) := by
      rw [k3.tid (.inl (by decide)) (by decide) (by decide), k2.tid (.inl (by decide)) (by decide) (by decide), v1]
    cases hd : op.divides with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine wp_assign hf h3 l3 v3 a3 fun σ₄ h4 k4 => ?_
      rw [← step_alu (p := x.prog) hd] at h4
      refine Rel.mk' hf h4 ?_ (.inl ?_)
      · simp only [liveAfter, hd, Bool.false_eq_true, ite_false, keep k4 (by decide), l3,
          step_alu hd, setReg_status]
      · simp only [liveAfter, hd, Bool.false_eq_true, ite_false]; exact ho
    | true =>
      have z3 := z3 hd
      simp only [ite_true]
      rw [wp_append]
      simp only [wp, run1, z3, l3, ev_lnot, ev_land, Option.some.injEq, exists_eq_left', LC.getS_bind,
        ite_true, old_ne hf ho, Nat.reduceLT, ite_false]
      have h4 := (h3.bind hf (j := 11) (by decide) (.bool (!isZero w (src.val s)))).bind hf (j := 12)
        (by decide) (.bool (decide (s.status = 0) && !isZero w (src.val s)))
      have ne : (aluId n w op (srcId x n src) = tid n 12) = False ∧
          (aluId n w op (srcId x n src) = tid n 11) = False := by
        constructor <;> cases w <;> cases op <;>
          simp only [aluId, coreId, tid_eq, Nat.reduceLT, Nat.reduceEqDiff,
            srcId_ne hf hm (by decide : 12 < 64) (by decide), srcId_ne hf hm (by decide : 11 < 64) (by decide)]
      rw [wp_append]
      refine wp_assign hf h4 (b := decide (s.status = 0) && !isZero w (src.val s))
        (y := aluVal w op (s.regs d) (src.val s)) ?_ ?_ ?_ fun σ₅ h5 k5 => ?_
      · simp only [LC.getS_bind, ite_true]
      · simp only [LC.getS_bind, ne, ite_false, v3]
      · simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_false, a3]
      refine wp_stopIf hf h5 (l := decide (s.status = 0)) (z := isZero w (src.val s)) ?_ ?_ hc.e2
        fun σ₆ h6 k6 => ?_
      · rw [keep k5 (by decide)]
        simp only [LC.getS_bind, old_ne hf ho, Nat.reduceLT, ite_false, l3]
      · rw [k5.tid (.inl (by decide)) (by decide) (by decide)]
        simp only [LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_false, z3]
      have e := step_div (p := x.prog) (s := s) (w := w) (d := d) (src := src) hd
      simp only at e
      rw [← e] at h6
      refine Rel.mk' hf h6 ?_ (.inr ⟨12, by decide, by simp only [liveAfter, hd, ite_true]⟩)
      rw [e, live_stop (by decide) (setReg_status _ _ _ _)]
      simp only [liveAfter, hd, ite_true]
      rw [k6.tid (.inl (by decide)) (by decide) (by decide), k5.tid (.inr (by decide)) (by decide) (by decide)]
      simp only [LC.getS_bind, ite_true]
  | be w d =>
    simp only [insnCode, wp_append]
    refine loadOld hb fun σ₁ h1 k1 v1 => ?_
    have hw : w.bytes ≤ 8 := by cases w <;> decide
    rw [wp_append]
    refine wp_mono (fun σ₂ ⟨h2, k2, v2⟩ => ?_) (be_sound hc hf h1 hw
      (fun k hk => hm _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)) v1 w.bytes (Nat.le_refl _))
    have l2 : σ₂.getS live = some (.bool (decide (s.status = 0))) := by
      rw [keep k2 (by omega), keep k1 (by decide), hl]
    refine wp_assign hf h2 l2 v2 ((k2.tid (.inl (by decide)) (by omega) (by decide)).trans v1)
      fun σ₃ h3 k3 => ?_
    have e : stepInsn x.prog s (.be w d) = if decide (s.status = 0) = true then
        s.setReg d (byteSwap w.bytes (s.regs d)) else s := by
      simp only [stepInsn]; by_cases h : s.status = 0 <;> simp [h]
    refine Rel.mk' hf (e ▸ h3) ?_ (.inl ho)
    rw [e, setReg_status]
    exact (keep k3 (by decide)).trans l2
  | lddw d v =>
    simp only [insnCode, wp_append]
    refine loadOld hb fun σ₁ h1 k1 v1 => ?_
    have l1 : σ₁.getS live = some (.bool (decide (s.status = 0))) := by rw [keep k1 (by decide), hl]
    refine wp_assign hf h1 l1 (h1.const _ (hm _ (by simp [SbpfInsn.consts]))) v1 fun σ₃ h3 k3 => ?_
    have e : stepInsn x.prog s (.lddw d v) = if decide (s.status = 0) = true then s.setReg d v else s := by
      simp only [stepInsn]; by_cases h : s.status = 0 <;> simp [h]
    refine Rel.mk' hf (e ▸ h3) ?_ (.inl ho)
    rw [e, setReg_status]
    exact (keep k3 (by decide)).trans l1
  | load w d b off =>
    simp only [insnCode, wp_append (is := windowCode _ _ _ _ _ _)]
    refine window_sound hc hf hu hg hb hl ho (hm _ (by simp [SbpfInsn.consts])) (hm _ (by simp [SbpfInsn.consts])) ?_
    intro σ₁ v ok k h1 k1 v22 v26 v27 v33 v34 vc v35
    rw [wp_append]
    refine get_sound hc hf h1 (hm _ (by simp [SbpfInsn.consts])) v22 v34 fun σ₁' h1' k1' v38 => ?_
    rw [wp_append]
    refine loadOld h1' fun σ₂ h2 k2 v2 => ?_
    rw [wp_append]
    have t : ∀ j, 1 ≤ j → j < 36 → σ₂.getS (tid n j) = σ₁.getS (tid n j) :=
      fun j h h' => (k2.tid (.inr h) (by decide) (by omega)).trans (k1'.tid (.inl h') (by decide) (by omega))
    have hget : σ₂.getS (getId n w) = some (.u64 (getVal w (s.regs b + off.signExtend 64 - x.prog.memBase) v)) := by
      rw [← v38]; cases w <;> exact k2.tid (.inr (by decide)) (by decide) (by decide)
    refine wp_assign hf h2 ((t 27 (by decide) (by decide)).trans v27) hget v2 fun σ₃ h3 k3 => ?_
    have t' : ∀ j, 11 ≤ j → j < 36 → σ₃.getS (tid n j) = σ₁.getS (tid n j) :=
      fun j h h' => (k3.tid (.inr h) (by decide) (by omega)).trans (t j (by omega) h')
    refine wp_stopIf hf h3 (l := decide (s.status = 0)) (z := !ok) ?_
      ((t' 35 (by decide) (by decide)).trans v35) hc.e3 fun σ₄ h4 k4 => ?_
    · rw [keep k3 (by decide), keep k2 (by decide), keep k1' (by decide), keep k1 (by decide), hl]
    have e := step_load (p := x.prog) (s := s) (w := w) (d := d) (b := b) (off := off)
    simp only at e
    have hv : ∀ hgo : (decide (s.status = 0) && ok) = true, v = s.field k := by
      intro hgo
      have hk : 14 ≤ k := by
        simp only [Bool.and_eq_true] at hgo
        have hs := hgo.2
        simp only [k, selField, hgo.1, hgo.2, Bool.and_self, ite_true, memField]
        obtain ⟨i, hw⟩ := Option.isSome_iff_exists.mp hs
        rw [hw]; exact Nat.le_add_right _ _
      have := h1.mem k hk (selField_lt _ _ _ _)
      rw [vc] at this; exact Option.some.inj (Option.some.inj this)
    have e' : (if (decide (s.status = 0) && ok) = true then s.setReg d (getVal w (s.regs b + off.signExtend 64 - x.prog.memBase) v) else s) =
        if (decide (s.status = 0) && ok) = true then s.setReg d (getVal w (s.regs b + off.signExtend 64 - x.prog.memBase) (s.field k)) else s := by
      by_cases hgo : (decide (s.status = 0) && ok) = true
      · rw [hv hgo]
      · simp only [hgo, Bool.false_eq_true, ite_false]
    rw [e', ← e] at h4
    refine Rel.mk' hf h4 ?_ (.inr ⟨27, by decide, rfl⟩)
    rw [e, live_stop (by decide) (setReg_status _ _ _ _), Bool.not_not, liveAfter,
      k4.tid (.inr (by decide)) (by decide) (by decide), t' 27 (by decide) (by decide), v27]
  | store w b off src =>
    simp only [insnCode, wp_append (is := windowCode _ _ _ _ _ _)]
    refine window_sound hc hf hu hg hb hl ho (hm _ (by simp [SbpfInsn.consts])) (hm _ (by simp [SbpfInsn.consts])) ?_
    intro σ₁ v ok k h1 k1 v22 v26 v27 v33 v34 vc v35
    rw [wp_append]
    have hs : ∀ c ∈ src.consts, c ∈ x.pool := fun c hc => hm c (by simp [SbpfInsn.consts, hc])
    refine wp_src hf h1 hs fun σ₁' h1' k1' v1 => ?_
    have t1 : ∀ j, 2 ≤ j → j < 64 → σ₁'.getS (tid n j) = σ₁.getS (tid n j) :=
      fun j h h' => k1'.tid (.inr h) (by decide) h'
    have hsrc := fun j h1 h2 => srcId_ne (j := j) hf hs h1 h2
    rw [wp_append]
    refine put_sound hc hf h1' (hm _ (by simp [SbpfInsn.consts])) ((t1 22 (by decide) (by decide)).trans v22)
      ((t1 34 (by decide) (by decide)).trans v34) v1 (fun j h1 h2 => hsrc j (by omega) (by omega)) fun σ₂ h2 k2 v2 => ?_
    have t : ∀ j, 2 ≤ j → j < 36 → σ₂.getS (tid n j) = σ₁.getS (tid n j) :=
      fun j h h' => (k2.tid (.inl h') (by decide) (by omega)).trans (t1 j h (by omega))
    generalize hy : putVal w (s.regs b + off.signExtend 64 - x.prog.memBase) v (src.val s) = y at v2
    have hk : k < x.prog.fields := selField_lt _ _ _ _
    have h3 := h2.bind hf (j := 10) (by decide)
      (.u64 (if (decide (s.status = 0) && ok) = true then y else v))
    have hlt : slot x.prog g u k < σ₂.cells.length := by
      obtain ⟨i, hw⟩ := h2.own k hk; exact (List.getElem?_eq_some_iff.mp hw).1
    rw [wp_append]
    simp only [wp, run1, t 27 (by decide) (by decide), t 34 (by decide) (by decide), v27, v34, v2, ite_u64,
      Option.some.injEq, exists_eq_left', LC.getS_bind, ite_true, tid_eq, Nat.reduceLT, Nat.reduceEqDiff,
      ite_false, t 33 (by decide) (by decide), v33, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by decide : 0 < 8), owns_slot hu hk, LC.cells_bind, hlt, and_self]
    have h4 := h3.setCell hk (v := if (decide (s.status = 0) && ok) = true then y else v)
      (s' := storeState x.prog w s (decide (s.status = 0) && ok) (s.regs b + off.signExtend 64) y)
      (store_field fun h => by simp only [Bool.and_eq_true] at h; exact h.2) store_others
    refine wp_stopIf hf h4 (l := decide (s.status = 0)) (z := !ok) ?_ ?_ hc.e3 fun σ₅ h5 k5 => ?_
    · simp only [LC.getS_setCell, LC.getS_bind, old_ne hf ho (j := 10) (by decide), ite_false]
      rw [keep k2 (by decide), keep k1' (by decide), keep k1 (by decide), hl]
    · simp only [LC.getS_setCell, LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_false, t 35 (by decide) (by decide), v35]
    have e := step_store (p := x.prog) (s := s) (w := w) (b := b) (off := off) (src := src)
    simp only at e
    have hv : ∀ hgo : (decide (s.status = 0) && ok) = true, v = s.field k := by
      intro hgo
      have hk : 14 ≤ k := by
        simp only [Bool.and_eq_true] at hgo
        have hs := hgo.2
        simp only [k, selField, hgo.1, hgo.2, Bool.and_self, ite_true, memField]
        obtain ⟨i, hw⟩ := Option.isSome_iff_exists.mp hs
        rw [hw]; exact Nat.le_add_right _ _
      have := h1.mem k hk (selField_lt _ _ _ _)
      rw [vc] at this; exact Option.some.inj (Option.some.inj this)
    have e' : storeState x.prog w s (decide (s.status = 0) && ok) (s.regs b + off.signExtend 64) y =
        storeState x.prog w s (decide (s.status = 0) && ok) (s.regs b + off.signExtend 64)
          (putVal w (s.regs b + off.signExtend 64 - x.prog.memBase) (s.field k) (src.val s)) := by
      by_cases hgo : (decide (s.status = 0) && ok) = true
      · rw [← hy, hv hgo]
      · simp only [storeState, hgo, Bool.false_eq_true, ite_false]
    rw [e', ← e] at h5
    refine Rel.mk' hf h5 ?_ (.inr ⟨27, by decide, rfl⟩)
    rw [e, live_stop (by decide) (storeState_status _ _ _ _ _ _), Bool.not_not, liveAfter,
      k5.tid (.inr (by decide)) (by decide) (by decide)]
    simp only [LC.getS_setCell, LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_false, t 27 (by decide) (by decide), v27]
    rfl
  | spill i r =>
    simp only [insnCode]
    split
    · rename_i hi
      have hk : x.prog.spillField i < x.prog.fields := by simp only [SbpfCfgProg.spillField, SbpfCfgProg.fields]; omega
      have h14 : 14 ≤ x.prog.spillField i := Nat.le_add_right _ _
      rw [wp_append]
      refine fieldCode_sound hf hu hg hb hk h14 (hm _ (by simp [SbpfInsn.consts])) fun σ₁ h1 k1 v33 v34 => ?_
      have l1 : σ₁.getS live = some (.bool (decide (s.status = 0))) := by rw [keep k1 (by decide), hl]
      have hr : r.val < 14 := by omega
      have hlt : slot x.prog g u (x.prog.spillField i) < σ₁.cells.length := by
        obtain ⟨v, hv⟩ := h1.own _ hk; exact (List.getElem?_eq_some_iff.mp hv).1
      have h3 := (h1.bind hf (j := 1) (by decide) (.u64 (s.regs r))).bind hf (j := 10) (by decide)
        (.u64 (if decide (s.status = 0) = true then s.regs r else s.field (x.prog.spillField i)))
      have e : stepInsn x.prog s (.spill i r) = if decide (s.status = 0) = true then s.setMem (x.prog.memWords + i) (s.regs r) else s := by
        simp only [stepInsn, hi, ite_true]; by_cases h : s.status = 0 <;> simp [h]
      have h4 := h3.setCell hk (v := if decide (s.status = 0) = true then s.regs r else s.field (x.prog.spillField i))
        (s' := stepInsn x.prog s (.spill i r)) (fun _ => by rw [e]; split <;> simp [field_setMem, SbpfCfgProg.spillField])
        (fun j hj => by
          rw [e]; split
          · rw [field_setMem, ite_eq_right]
            rcases hj with hj | hj
            · exact hj
            · simp only [memField]; omega
          · rfl)
      simp only [wp, run1, h1.var _ hr, varPtr, h1.vals _ hr, field_reg, v33, v34, l1, ite_u64, Option.some.injEq, exists_eq_left',
        LC.getS_bind, old_ne hf ho, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by decide : 0 < 8), owns_slot hu hk, LC.cells_bind, hlt, and_self]
      refine Rel.mk' hf h4 ?_ (.inl ho)
      simp only [liveAfter, LC.getS_setCell, LC.getS_bind, old_ne hf ho, Nat.reduceLT, ite_false, l1]
      rw [e]; split <;> rfl
    · rename_i hi
      have e : stepInsn x.prog s (.spill i r) = s := by simp only [stepInsn, hi, ite_false, ite_self]
      rw [e]; exact Rel.mk' hf hb hl (.inl ho)
  | fill d i =>
    simp only [insnCode]
    split
    · rename_i hi
      have hk : x.prog.spillField i < x.prog.fields := by simp only [SbpfCfgProg.spillField, SbpfCfgProg.fields]; omega
      have h14 : 14 ≤ x.prog.spillField i := Nat.le_add_right _ _
      rw [wp_append]
      refine fieldCode_sound hf hu hg hb hk h14 (hm _ (by simp [SbpfInsn.consts])) fun σ₁ h1 k1 v33 v34 => ?_
      rw [wp_append]
      refine loadOld h1 fun σ₂ h2 k2 v2 => ?_
      have l2 : σ₂.getS live = some (.bool (decide (s.status = 0))) := by rw [keep k2 (by decide), keep k1 (by decide), hl]
      refine wp_assign hf h2 l2 ((k2.tid (.inr (by decide)) (by decide) (by decide)).trans v34) v2 fun σ₃ h3 k3 => ?_
      have e : stepInsn x.prog s (.fill d i) =
          if decide (s.status = 0) = true then s.setReg d (s.field (x.prog.spillField i)) else s := by
        simp only [stepInsn, hi, ite_true, SbpfCfgProg.spillField, field_mem]; by_cases h : s.status = 0 <;> simp [h]
      refine Rel.mk' hf (e ▸ h3) ?_ (.inl ho)
      rw [e, setReg_status]
      exact (keep k3 (by decide)).trans l2
    · rename_i hi
      have e : stepInsn x.prog s (.fill d i) = s := by simp only [stepInsn, hi, ite_false, ite_self]
      rw [e]; exact Rel.mk' hf hb hl (.inl ho)
  | trap =>
    simp only [insnCode, wp_append]
    simp only [wp, run1, hl, ev_lnot, ev_land, Option.some.injEq, exists_eq_left', LC.getS_bind, ite_true, old_ne hf ho, Nat.reduceLT,
      ite_false]
    have h2 := (hb.bind hf (j := 11) (by decide) (.bool (!decide (s.status = 0)))).bind hf (j := 12) (by decide)
      (.bool (decide (s.status = 0) && !decide (s.status = 0)))
    have l2 : ((σ.bind (tid n 11) (.bool (!decide (s.status = 0)))).bind (tid n 12)
        (.bool (decide (s.status = 0) && !decide (s.status = 0)))).getS live = some (.bool (decide (s.status = 0))) := by
      simp only [LC.getS_bind, old_ne hf ho, Nat.reduceLT, ite_false, hl]
    refine wp_stopIf hf h2 l2 l2 (hm _ (by simp [SbpfInsn.consts])) fun σ₃ h3 k3 => ?_
    have e : stepInsn x.prog s .trap =
        if (decide (s.status = 0) && decide (s.status = 0)) = true then { s with status := Status.callDepth } else s := by
      simp only [stepInsn]; by_cases h : s.status = 0 <;> simp [h]
    refine Rel.mk' hf (e ▸ h3) ?_ (.inr ⟨12, by decide, rfl⟩)
    rw [e, live_stop (by decide) rfl, liveAfter, k3.tid (.inl (by decide)) (by decide) (by decide)]
    simp only [LC.getS_bind, ite_true]

/-- The code of a block's body. -/
theorem body_sound (hc : Consts x) (hu : u < 32) (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) :
    ∀ (is : List SbpfInsn) {n : Nat} {live : Id} {s : SbpfState} {σ : LC}, 32 + x.pool.length ≤ n →
      n + stride * is.length ≤ 2 ^ 32 → Rel x g u n live s σ →
      (∀ i ∈ is, ∀ c ∈ i.consts x.prog, c ∈ x.pool) →
      wp (owns x.prog g u) (bodyCode x n live is)
        (Rel x g u (n + stride * is.length) (liveAtEnd n live is) (is.foldl (stepInsn x.prog) s)) σ
  | [], n, live, s, σ, _, _, h, _ => h
  | i :: is, n, live, s, σ, h1, h2, h, hm => by
    have e : n + stride * (i :: is).length = n + stride + stride * is.length := by
      simp only [List.length_cons, Nat.mul_succ]; omega
    rw [bodyCode, wp_append, e]
    refine wp_mono (fun σ₁ h' => ?_) (insn_sound hc ⟨h1, by omega⟩ hu hg h (hm i (by simp)))
    exact body_sound hc hu hg is (by omega) (by omega) h' fun j hj => hm j (by simp [hj])

end

#leanspv_verify_axioms insn_sound
#leanspv_verify_axioms body_sound

end LeanSpv.Sbpf
