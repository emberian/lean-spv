import LeanSpv.Sbpf.Fragments

/-!
# Charging a block and choosing a successor (`LeanSpv.Sbpf.ControlSound`)

`charge_sound` for the code at the start of each block and `br_sound` for the code before a
conditional branch.
-/

namespace LeanSpv.Sbpf

set_option linter.unusedSimpArgs false

open LeanSpv.Core (Id)
open LeanSpv.Simt

section
variable {x : Ctx} {g u n : Nat} {s : SbpfState} {σ : LC} {q : Nat → Bool}

/-! ## Charging and branching -/

theorem charge_eq (c : Nat) (hc : c < 2 ^ 64) (s : SbpfState) :
    let l := decide (s.status = 0)
    let e := (BitVec.ofNat 64 c).ule s.cu
    charge c s = { s with
      cu := if l && e then s.cu - BitVec.ofNat 64 c else s.cu
      status := if l && !e then Status.outOfCu else s.status } := by
  have h : (BitVec.ofNat 64 c).ule s.cu = decide (c ≤ s.cu.toNat) := by
    rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  simp only [charge, h]
  have h' : (s.cu.toNat < c) = ¬ c ≤ s.cu.toNat := propext (Nat.not_le).symm
  simp only [h']
  by_cases h1 : s.status = 0 <;> by_cases h2 : c ≤ s.cu.toNat <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false, decide_true,
      decide_false, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true]

theorem charge_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {c : Nat} (hc' : c < 2 ^ 64)
    (hm : .u64 (BitVec.ofNat 64 c) ∈ x.pool) :
    wp q (chargeCode x n (.u64 (BitVec.ofNat 64 c)))
      (Rel x g u (n + stride) (tid n 4) (charge c s)) σ := by
  have c1 : cuField < 14 := by decide
  have c2 : statusField < 14 := by decide
  have o := fun {r : Id} (hr : r.toNat < n) {j : Nat} (hj : j < 64) => old_ne (j := j) hf hr hj
  have hne : (cuField = statusField) = False := by decide
  have hq := h.vals _ c2
  simp only [chargeCode, wp, run1, h.var _ c1, h.var _ c2, varPtr, h.vals _ c1, h.vals _ c2,
    Option.some.injEq, exists_eq_left', LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true,
    ite_false, h.const _ hc.c0, h.const _ hm, h.const _ hc.e1, o (k_lt hf hc.c0), o (k_lt hf hm),
    o (k_lt hf hc.e1), o (vid_lt hf c1), o (vid_lt hf c2), ev_eq, ev_uge, ev_land, ev_lnot, ev_iSub, ite_u64,
    LC.vals_bind, LC.vals_setVal, LC.getS_setVal, List.length_set, h.len, c1, c2, field_cuField,
    field_statusField]
  have hs : (s.status == 0#64) = decide (s.status = 0) := rfl
  rw [hs]
  have e := charge_eq c hc' s
  simp only at e
  have b1 := (((((((h.bind hf (j := 0) (by decide) (.u64 s.cu)).bind hf (j := 1) (by decide)
    (.u64 s.status)).bind hf (j := 2) (by decide) (.bool (decide (s.status = 0)))).bind hf (j := 3) (by decide)
    (.bool ((BitVec.ofNat 64 c).ule s.cu))).bind hf (j := 4) (by decide)
    (.bool (decide (s.status = 0) && (BitVec.ofNat 64 c).ule s.cu))).bind hf (j := 5) (by decide)
    (.u64 (s.cu - BitVec.ofNat 64 c))).bind hf (j := 6) (by decide)
    (.u64 (if (decide (s.status = 0) && (BitVec.ofNat 64 c).ule s.cu) = true then s.cu - BitVec.ofNat 64 c
      else s.cu))).setVal c1
      (s' := { s with cu := if (decide (s.status = 0) && (BitVec.ofNat 64 c).ule s.cu) = true then
        s.cu - BitVec.ofNat 64 c else s.cu }) (field_cuField _) fun j hj => by simp [field_cu, hj]
  have b2 := (((b1.bind hf (j := 7) (by decide) (.bool (!(BitVec.ofNat 64 c).ule s.cu))).bind hf (j := 8)
    (by decide) (.bool (decide (s.status = 0) && !(BitVec.ofNat 64 c).ule s.cu))).bind hf (j := 9) (by decide)
    (.u64 (if (decide (s.status = 0) && !(BitVec.ofNat 64 c).ule s.cu) = true then Status.outOfCu
      else s.status))).setVal c2 (s' := charge c s) (by rw [field_statusField, e])
      fun j hj => by rw [e]; simp [field_cu, field_status, hj, SbpfState.field]
  refine Rel.mk' hf b2 ?_ (.inr ⟨4, by decide, rfl⟩)
  simp only [LC.getS_bind, LC.getS_setVal, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, e]
  by_cases h1 : s.status = 0 <;> cases (BitVec.ofNat 64 c).ule s.cu <;>
    simp only [h1, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false, (by decide : ¬ Status.outOfCu = 0)]

theorem pay_sound (hc : Consts x) (hf : Fresh x n) (h : Base x g u s σ) {b : SbpfBlock} (hb : b.cost < 2 ^ 64)
    (hm : b.costConst ∈ x.pool) :
    wp q (payCode x n b) (Rel x g u (n + stride) (tid n 4) (charge b.cost s)) σ := by
  unfold payCode
  split
  · rename_i h0
    have hs : statusField < 14 := by decide
    have e : charge b.cost s = s := by
      obtain ⟨_, _, _, _⟩ := s
      simp [charge, h0]
    simp only [freeCode, wp, run1, h.var _ hs, varPtr, h.vals _ hs, field_statusField, Option.some.injEq, exists_eq_left',
      LC.getS_bind, ite_true, h.const _ hc.c0, old_ne hf (k_lt hf hc.c0) (by decide : 1 < 64), ite_false, ev_eq, e]
    refine Rel.mk' hf ((h.bind hf (by decide) _).bind hf (by decide) _) ?_ (.inr ⟨4, by decide, rfl⟩)
    simp only [LC.getS_bind, ite_true]
    rfl
  · exact charge_sound hc hf h hb hm

/-- The branch condition: the comparison in a running lane, the way out in a stopped one. -/
theorem br_sound (hc : Consts x) (hf : Fresh x n) {live : Id} (h : Rel x g u n live s σ) {c : SbpfCond}
    {d : SbpfReg} {src : SbpfSrc} {t f : Id} (hm : ∀ c ∈ src.consts, c ∈ x.pool) :
    wp q (termCode x n live (.br c d src t f)) (fun σ' => Base x g u s σ' ∧ σ'.getS (tid n 11) =
      some (.bool (if s.status = 0 then evalCond c (s.regs d) (src.val s) else x.drain.first t f))) σ := by
  obtain ⟨hb, ho, hl⟩ := h
  have hd : d.val < 14 := by omega
  simp only [termCode, wp_append]
  refine wp_loadVar hf hb hd (by decide) ?_
  rw [wp_append]
  refine wp_src hf (hb.bind hf (j := 0) (by decide) _) hm fun σ₂ h2 k2 v2 => ?_
  have v0 : σ₂.getS (tid n 0) = some (.u64 (s.regs d)) := by
    rw [k2.tid (.inl (by decide)) (by decide) (by decide)]
    simp only [LC.getS_bind, ite_true, field_reg]
  have l2 : σ₂.getS live = some (.bool (decide (s.status = 0))) := by
    rw [k2.old hf (by decide) ho]
    simp only [LC.getS_bind, old_ne hf ho, Nat.reduceLT, ite_false, hl]
  have core : wp q (condCode x n c (tid n 0) (srcId x n src)) (fun σ₃ => Base x g u s σ₃ ∧
      σ₃.getS live = some (.bool (decide (s.status = 0))) ∧
      σ₃.getS (tid n 8) = some (.bool (evalCond c (s.regs d) (src.val s)))) σ₂ := by
    cases c <;>
      simp only [condCode, wp, run1, v0, v2, ev_eq, ev_ne, ev_ugt, ev_uge, ev_ult, ev_ule, ev_sgt, ev_sge,
        ev_slt, ev_sle, ev_and, Option.some.injEq, exists_eq_left', LC.getS_bind, ite_true,
        h2.const _ hc.c0, old_ne hf (k_lt hf hc.c0), old_ne hf ho, Nat.reduceLT, ite_false, l2, evalCond,
        and_true, true_and]
    case jset => exact ⟨(h2.bind hf (by decide) _).bind hf (by decide) _, rfl⟩
    all_goals exact h2.bind hf (by decide) _
  rw [wp_append]
  refine wp_mono (fun σ₃ ⟨h3, l3, v3⟩ => ?_) core
  cases hfst : x.drain.first t f with
  | true =>
    simp only [ite_true, wp, run1, l3, v3, ev_lnot, ev_lor, Option.some.injEq, exists_eq_left',
      LC.getS_bind, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, ite_false]
    refine ⟨(h3.bind hf (by decide) _).bind hf (by decide) _, ?_⟩
    by_cases hs : s.status = 0 <;> simp [hs]
  | false =>
    simp only [Bool.false_eq_true, ite_false, wp, run1, l3, v3, ev_land, Option.some.injEq,
      exists_eq_left', LC.getS_bind, ite_true]
    refine ⟨h3.bind hf (by decide) _, ?_⟩
    by_cases hs : s.status = 0 <;> simp [hs]

/-! ## Between record and variables -/

/-- The record holds `s`. -/
def Record (p : SbpfCfgProg) (g u : Nat) (s : SbpfState) (c : Cells) : Prop :=
  ∀ k, k < p.fields → c[slot p g u k]? = some (some (s.field k))

/-- While the entry block copies the record: fields below `m` are in their variables. -/
structure Loading (x : Ctx) (g u : Nat) (s : SbpfState) (m : Nat) (σ : LC) : Prop where
  ssbo  : σ.getS idSsbo = some (.ptr ⟨.storageBuffer, 0, 0, .u64⟩)
  base  : ∃ b : BitVec 32, σ.getS idBase = some (.u32 b) ∧ b.toNat = slot x.prog g u 0
  var   : ∀ k, k < 14 → σ.getS (vid k) = some (varPtr k)
  const : ∀ c ∈ x.pool, σ.getS (x.k c) = some c
  vals  : ∀ k, k < m → σ.vals[k]? = some (some (s.field k))
  len   : σ.vals.length = 14
  record : Record x.prog g u s σ.cells

theorem Loading.toBase {σ : LC} (h : Loading x g u s 14 σ) : Base x g u s σ :=
  ⟨h.ssbo, h.base, h.var, h.const, h.vals, h.len, fun k _ hk => h.record k hk,
    fun k hk => ⟨_, h.record k hk⟩⟩

/-- Element index of field `k`, as the code computes it. -/
theorem fieldIndex {p : SbpfCfgProg} (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32) {b : BitVec 32}
    (hb : b.toNat = slot p g u 0) {k : Nat} (hk : k < p.fields) :
    (b + BitVec.ofNat 32 (k * 32)).toNat = slot p g u k := by
  have h := Nat.lt_of_lt_of_le (slot_lt hu hk) hg
  have e : slot p g u k = slot p g u 0 + k * 32 := by simp only [slot]; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
  omega

theorem small_field (p : SbpfCfgProg) {k : Nat} (hk : k < 14) : k < p.fields :=
  Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)

/-- Copy one field. -/
theorem copyIn_step (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) {m : Nat} (hm : m < 14) {σ₁ : LC} (h1 : Loading x g u s m σ₁) :
    wp (owns x.prog g u) (copyIn x n m) (Loading x g u s (m + 1)) σ₁ := by
  obtain ⟨h1, ⟨b, h2, h2'⟩, h3, h4, h5, h6, h7⟩ := h1
  have hk := small_field x.prog (show m < 14 by omega)
  have o := fun {r : Id} (hr : r.toNat < n) {j : Nat} (hj : j < 64) => old_ne (j := j) hf hr hj
  have idx := fieldIndex hu hg h2' hk
  have hv := vid_lt hf (show m < 14 by omega)
  have hd := k_lt hf (hc.df m (by omega))
  have cm := h4 _ (hc.df m (by omega))
  rw [fieldConst] at hd cm
  have hb := small_lt hf (r := idBase) (by decide)
  have hs := small_lt hf (r := idSsbo) (by decide)
  have lt : ∀ i, i < 3 → 3 * m + i < 64 := by intro i hi; omega
  have lt0 : 3 * m < 64 := by omega
  simp only [copyIn, fieldConst, wp, run1, h2, cm,
    ev_iAdd', Option.some.injEq, exists_eq_left', LC.getS_bind, o hs lt0, h1, ite_true, ite_false,
    ElemTy.bytes, idx, Nat.zero_add, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 8),
    owns_slot hu hk, and_self, LC.cells_bind, h7 m hk, o hv lt0, o hv (lt 1 (by decide)),
    o hv (lt 2 (by decide)), h3 m (by omega), varPtr, LC.vals_bind, h6, (show m < 14 by omega)]
  have ne : ∀ {r : Id}, r.toNat < n → (((((σ₁.bind (tid n (3 * m)) (.u32 (b + BitVec.ofNat 32 (m * 32)))).bind
      (tid n (3 * m + 1)) (.ptr ⟨.storageBuffer, 0, 8 * slot x.prog g u m, .u64⟩)).bind (tid n (3 * m + 2))
      (.u64 (s.field m))).setVal m (s.field m)).getS r) = σ₁.getS r := by
    intro r hr
    simp only [LC.getS_setVal, LC.getS_bind, o hr lt0, o hr (lt 1 (by decide)), o hr (lt 2 (by decide)),
      ite_false]
  refine ⟨?_, ⟨b, ?_, h2'⟩, fun k hk => ?_, fun c hc => ?_, fun k hk => ?_, by simp [h6], h7⟩
  · rw [ne hs, h1]
  · rw [ne hb, h2]
  · rw [ne (vid_lt hf hk), h3 k hk]
  · rw [ne (k_lt hf hc), h4 c hc]
  · by_cases hkm : k = m
    · subst hkm
      have hk14 : k < 14 := by omega
      simp [h6, hk14]
    · rw [LC.vals_setVal, LC.vals_bind, LC.vals_bind, LC.vals_bind,
        List.getElem?_set_ne (Ne.symm hkm), h5 k (by omega)]

theorem copyIn_sound (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Loading x g u s 0 σ) : ∀ m, m ≤ 14 →
    wp (owns x.prog g u) ((List.range m).flatMap (copyIn x n)) (Loading x g u s m) σ
  | 0, _ => h
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, wp_append]
    refine wp_mono (fun σ₁ h1 => ?_) (copyIn_sound hc hf hu hg h m (by omega))
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact copyIn_step hc hf hu hg (by omega) h1

theorem copyOut_sound (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Base x g u s σ) : ∀ m, m ≤ 14 →
    wp (owns x.prog g u) ((List.range m).flatMap (copyOut x n)) (fun σ' => Base x g u s σ' ∧
      ∀ k, k < m → σ'.cells[slot x.prog g u k]? = some (some (s.field k))) σ
  | 0, _ => ⟨h, by simp⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, wp_append]
    refine wp_mono (fun σ₁ ⟨h1, hd⟩ => ?_) (copyOut_sound hc hf hu hg h m (by omega))
    obtain ⟨b, h2, h2'⟩ := h1.base
    have hk := small_field x.prog (show m < 14 by omega)
    have o := fun {r : Id} (hr : r.toNat < n) {j : Nat} (hj : j < 64) => old_ne (j := j) hf hr hj
    have idx := fieldIndex hu hg h2' hk
    have hv := vid_lt hf (show m < 14 by omega)
    have cm := h1.const _ (hc.df m (by omega))
    rw [fieldConst] at cm
    have hs := small_lt hf (r := idSsbo) (by decide)
    have lt : ∀ i, i < 3 → 3 * m + i < 64 := by intro i hi; omega
    have lt0 : 3 * m < 64 := by omega
    have t1 : (tid n (3 * m + 1) = tid n (3 * m + 2)) = False := by
      rw [tid_eq (lt 1 (by decide)) (lt 2 (by decide))]; exact eq_false (by omega)
    have hlt : slot x.prog g u m < σ₁.cells.length := by
      obtain ⟨w, hw⟩ := h1.own m hk; exact (List.getElem?_eq_some_iff.mp hw).1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, copyOut, fieldConst, wp, run1, h2, cm,
      ev_iAdd', Option.some.injEq, exists_eq_left', LC.getS_bind, o hs lt0, h1.ssbo, ite_true, ite_false,
      ElemTy.bytes, idx, Nat.zero_add, o hv lt0, o hv (lt 1 (by decide)), h1.var m (by omega), varPtr,
      LC.vals_bind, h1.vals m (by omega), t1, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 8),
      owns_slot hu hk, LC.cells_bind, hlt, and_self]
    refine ⟨(((h1.bind hf lt0 _).bind hf (lt 1 (by decide)) _).bind hf (lt 2 (by decide)) _).setCell hk
      (fun _ => rfl) fun _ _ => rfl, fun k hk' => ?_⟩
    by_cases hkm : k = m
    · subst hkm; simp [hlt]
    · rw [LC.cells_setCell, List.getElem?_set_ne (fun e => hkm (slot_inj.mp e).symm)]
      exact hd k (by omega)

/-- What a lane starts with. -/
structure Starting (x : Ctx) (g u : Nat) (s : SbpfState) (σ : LC) : Prop where
  ssbo  : σ.getS idSsbo = some (.ptr ⟨.storageBuffer, 0, 0, .u64⟩)
  lane  : σ.getS idLocal = some (.u32 (BitVec.ofNat 32 u))
  group : σ.getS idGroup = some (.u32 (BitVec.ofNat 32 g))
  const : ∀ c ∈ x.pool, σ.getS (x.k c) = some c
  vals  : σ.vals = []
  record : Record x.prog g u s σ.cells

theorem declare_sound (h : Starting x g u s σ) (hp : 32 + x.pool.length ≤ 2 ^ 32) : ∀ m, m ≤ 14 →
    wp q ((List.range m).map fun k => .variable (vid k) .function .u64 1) (fun σ' =>
      (∀ r : Id, r.toNat < 16 ∨ 32 ≤ r.toNat → σ'.getS r = σ.getS r) ∧
      (∀ k, k < m → σ'.getS (vid k) = some (varPtr k)) ∧
      σ'.vals.length = m ∧ σ'.cells = σ.cells) σ
  | 0, _ => ⟨fun _ _ => rfl, by simp, by simp [h.vals], rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, wp_append]
    refine wp_mono (fun σ₁ ⟨h1, h2, h3, h4⟩ => ?_) (declare_sound h hp m (by omega))
    have vn : ∀ k, k < 14 → (vid k).toNat = 16 + k := by
      intro k hk; rw [vid, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [List.map_cons, List.map_nil, wp, run1, Option.some.injEq, exists_eq_left', h3]
    have e : ∀ r, ({ σ₁.bind (vid m) (varPtr m) with vals := σ₁.vals ++ [none] } : LC).getS r =
        if r = vid m then some (varPtr m) else σ₁.getS r := fun r => LC.getS_bind σ₁ (vid m) r (varPtr m)
    refine ⟨fun r hr => ?_, fun k hk => ?_, by simp [h3], h4⟩
    · have : ¬ r = vid m := by
        intro hr'; have := vn m (by omega); rw [← hr'] at this; omega
      rw [e, ← h1 r hr]; simp only [this, ite_false]
    · rw [e]
      by_cases hkm : k = m
      · subst hkm; simp only [ite_true]
      · have : ¬ vid k = vid m := by
          intro hr'
          have h5 := vn m (by omega)
          rw [← hr', vn k (by omega)] at h5; omega
        simp only [this, ite_false]; exact h2 k (by omega)

/-- The prologue up to the first field. -/
theorem prologue_start (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Starting x g u s σ) :
    wp q ((List.range memField).map (fun k => .variable (vid k) .function .u64 1) ++
      [.bin idOffset .iMul idGroup (x.k (groupConst x.prog)), .bin idBase .iAdd idOffset idLocal]) (Loading x g u s 0) σ := by
  have hp : 32 + x.pool.length ≤ 2 ^ 32 := by
    have := hf.lo; have := hf.hi; simp only [stride] at *; omega
  have kn : ∀ c ∈ x.pool, 32 ≤ (x.k c).toNat := by
    intro c hc
    have h3 := List.idxOf_lt_length_of_mem hc
    rw [Ctx.k, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  rw [wp_append]
  refine wp_mono (fun σ₁ ⟨h1, h2, h3, h4⟩ => ?_) (declare_sound h hp 14 (Nat.le_refl _))
  have cg := (h1 _ (.inr (kn _ hc.dg))).trans (h.const _ hc.dg)
  have lo : ∀ r : Id, r.toNat < 16 → σ₁.getS r = σ.getS r := fun r hr => h1 r (.inl hr)
  have ng : (x.k (groupConst x.prog) = idOffset) = False := eq_false fun e => by
    have := kn _ hc.dg; rw [e] at this; exact absurd this (by decide)
  rw [groupConst] at cg ng
  simp only [groupConst, wp, run1, lo _ (by decide : idGroup.toNat < 16), h.group, cg, ev_iMul',
    Option.some.injEq, exists_eq_left', LC.getS_bind, ite_true, (by decide : (idLocal = idOffset) = False),
    ite_false, lo _ (by decide : idLocal.toNat < 16), h.lane, ev_iAdd']
  refine ⟨?_, ⟨BitVec.ofNat 32 g * BitVec.ofNat 32 (x.prog.fields * 32) + BitVec.ofNat 32 u, ?_, ?_⟩, fun k hk => ?_,
    fun c hc => ?_, by simp, by exact h3, ?_⟩
  · simp only [LC.getS_bind, (by decide : (idSsbo = idBase) = False), (by decide : (idSsbo = idOffset) = False),
      ite_false, lo _ (by decide : idSsbo.toNat < 16), h.ssbo]
  · simp only [LC.getS_bind, ite_true]
  · have e : (g + 1) * x.prog.fields * 32 = g * x.prog.fields * 32 + x.prog.fields * 32 := by
      rw [Nat.succ_mul, Nat.add_mul]
    have hp := fields_pos x.prog
    have e2 : g * (x.prog.fields * 32) = g * x.prog.fields * 32 := (Nat.mul_assoc _ _ _).symm
    have hg' : g < 2 ^ 32 := by
      have : g ≤ g * x.prog.fields := Nat.le_mul_of_pos_right _ hp
      omega
    have hS : x.prog.fields * 32 % 2 ^ 32 = x.prog.fields * 32 ∨ g = 0 := by
      by_cases h0 : g = 0
      · exact .inr h0
      · have : x.prog.fields ≤ g * x.prog.fields := Nat.le_mul_of_pos_left _ (by omega)
        exact .inl (Nat.mod_eq_of_lt (by omega))
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hg']
    rcases hS with hS | h0
    · rw [hS, e2]; simp only [slot]; omega
    · subst h0; simp only [slot]; omega
  · have : (vid k).toNat = 16 + k := by rw [vid, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have n1 : (vid k = idBase) = False := eq_false fun e => by rw [e] at this; simp [idBase] at this; omega
    have n2 : (vid k = idOffset) = False := eq_false fun e => by rw [e] at this; simp [idOffset] at this; omega
    simp only [LC.getS_bind, n1, n2, ite_false, h2 k hk]
  · have := kn c hc
    have n1 : (x.k c = idBase) = False := eq_false fun e => by rw [e] at this; exact absurd this (by decide)
    have n2 : (x.k c = idOffset) = False := eq_false fun e => by rw [e] at this; exact absurd this (by decide)
    simp only [LC.getS_bind, n1, n2, ite_false]
    exact (h1 _ (.inr this)).trans (h.const c hc)
  · simp only [LC.cells_bind, h4]; exact h.record

theorem prologue_sound (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Starting x g u s σ) :
    wp (owns x.prog g u) (prologue x n) (Base x g u s) σ := by
  rw [prologue, wp_append]
  refine wp_mono (fun σ₁ h1 => ?_) (prologue_start hc hf hu hg h)
  exact wp_mono (fun _ h => h.toBase) (copyIn_sound hc hf hu hg h1 14 (Nat.le_refl _))

end

#leanspv_verify_axioms prologue_sound
#leanspv_verify_axioms copyOut_sound
#leanspv_verify_axioms charge_sound
#leanspv_verify_axioms br_sound

end LeanSpv.Sbpf
