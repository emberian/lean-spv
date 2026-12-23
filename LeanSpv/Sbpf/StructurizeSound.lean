import LeanSpv.Sbpf.Structurize
import LeanSpv.Sbpf.ProgramSound

/-!
# The structurizer is correct (`LeanSpv.Sbpf.StructurizeSound`)

`structurize_refines`: for every flat program whose instructions leave `r11` alone, running the blocks of `structurize p`
ends in the state in which running `p` ends. The two agree on the status, and unless the lane ran out of units, on the
registers `r0` to `r10`, the window and the units that are left.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

variable {p : JumpProg}

/-! ## Regions -/

section
variable (hu : ∀ i ∈ p.code.toList, i.user = true)
include hu

theorem user_at {pc : Nat} {i : JumpInsn} (h : p.code[pc]? = some i) : i.user = true :=
  hu i (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))

theorem chunk_straight (joint : Nat → Bool) : ∀ (f pc : Nat),
    Straight p pc (chunk p joint f pc).1 (chunk p joint f pc).2.1 (chunk p joint f pc).2.2
  | 0, pc => .nil pc
  | f + 1, pc => by
    unfold chunk
    split
    · rename_i i hi
      have hui : i.user = true := user_at hu hi
      split
      · exact .last hi hui
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        exact .cons hi hui hc.1 (chunk_straight joint f (pc + 1))
    · rename_i t is ht
      have hui : ∀ i ∈ is, i.user = true ∧ i.faults = false := by
        have := user_at hu ht
        simpa only [JumpInsn.user, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] using this
      split
      · have := Straight.ja ht hui (.nil t)
        rwa [List.append_nil] at this
      · exact .ja ht hui (chunk_straight joint f t)
    · rename_i he; exact .exit he
    · exact .nil pc

theorem guardAt_guarded {joint : Nat → Bool} {f pc : Nat} {g : SbpfGuard} {y n : Nat}
    (h : guardAt p joint f pc = some (g, y, n)) : Guarded p pc g y n := by
  unfold guardAt at h
  simp only at h
  split at h
  · rename_i c d src t hj
    split at h
    · rename_i hf
      cases h
      have := user_at hu hj
      simp only [JumpInsn.user, Bool.and_eq_true, bne_iff_ne] at this
      refine (chunk_straight hu joint f pc).guard (fun i hi => ?_) hj this.1 this.2
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hf
      exact hf.2 i hi
    · cases h
  · cases h

/-- The region does what the code from `e` does. -/
def Region.Ok (p : JumpProg) (r : Region) (e : Nat) : Prop := match r.stmt with
  | none => r.out = .one e
  | some s => Goes p s e r.out.ending

omit hu in
theorem Region.Ok.goes {r : Region} {e : Nat} (h : r.Ok p e) : Goes p r.code e r.out.ending := by
  unfold Region.Ok at h
  unfold Region.code
  split at h
  · rename_i hs; rw [hs, h]; exact .skip e
  · rename_i hs; rw [hs]; exact h

omit hu in
theorem final_cap (m : Nat) (s : SbpfState) : p.final m s = p.final (cap p m) s := by
  unfold cap
  split
  · rfl
  · rename_i h; rw [JumpProg.final_end (Nat.not_lt.mp h), JumpProg.final_end (Nat.le_refl _)]

omit hu in
theorem Region.Ok.dyn {r : Region} {e : Nat} (h : r.Ok p e) : Goes p (r.dyn p).1 e (Dyn (r.dyn p).2) := by
  have hg := h.goes
  unfold Region.Ok at h
  unfold Region.dyn
  cases ho : r.out with
  | one m =>
    cases hs : r.stmt with
    | none =>
      rw [hs, ho] at h; cases h
      exact .setPc fun s _ => final_cap _ s
    | some s =>
      rw [hs, ho] at h
      exact .seq h (.setPc fun s _ => final_cap _ s)
  | many L => rw [ho] at hg; exact hg

omit hu in
theorem Region.Ok.after {s : SbpfStmt} {r : Region} {e m : Nat} (hs : Goes p s e (At m)) (h : r.Ok p m) : (r.after s).Ok p e := by
  unfold Region.Ok at h
  unfold Region.after
  split
  · rename_i hn; rw [hn] at h; simp only [Region.Ok, h]; exact hs
  · rename_i t ht; rw [ht] at h; exact .seq hs h

variable {indeg : Nat → Nat} {f : Nat} {rec : Task → Region} (hr : ∀ t, (rec t).Ok p t.pc)
include hr

theorem plain_ok (t : Task) : (plain p indeg f rec t).Ok p t.pc := by
  unfold plain
  simp only
  split
  · rename_i g y n hg
    have hG := guardAt_guarded hu hg
    split
    · rfl
    · have ha := hr { t with enter := 0, pc := y, cnt := 1 }
      have hb := hr { t with enter := 0, pc := n, cnt := 1, gas := (rec { t with enter := 0, pc := y, cnt := 1 }).left }
      split
      · rename_i heq
        have ga := ha.goes
        have gb := hb.goes
        rw [← heq] at gb
        split
        · rename_i m hm
          rw [hm] at ga gb
          exact .after (.ite hG ga gb) (hr _)
        · rename_i L hL
          rw [hL] at ga gb
          exact Goes.ite hG ga gb
      · exact Goes.ite hG (ha.dyn.mono fun _ _ h => ⟨List.mem_append_left _ h.1, h.2⟩)
          (hb.dyn.mono fun _ _ h => ⟨List.mem_append_right _ h.1, h.2⟩)
  · split
    · rfl
    · exact .after (.code (chunk_straight hu _ f t.pc)) (hr _)

theorem whileAt_ok {t : Task} {r : Region} (h : whileAt p indeg f rec t = .ok r) : r.Ok p t.pc := by
  unfold whileAt at h
  simp only at h
  split at h
  · rename_i g y n hg
    have hG := guardAt_guarded hu hg
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hb := (hr { stops := t.pc :: t.stops, pc := y, gas := t.gas }).goes
      rw [hc.1] at hb
      exact .after (.loop hG hb) (hr _)
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hb := (hr { stops := t.pc :: t.stops, pc := n, gas := (rec { stops := t.pc :: t.stops, pc := y, gas := t.gas }).left }).goes
        rw [hc.1] at hb
        exact .after (.loop hG.flip hb) (hr _)
      · cases h
  · cases h

theorem doWhileAt_ok {t : Task} {r : Region} (h : doWhileAt p indeg f rec t = .ok r) : r.Ok p t.pc := by
  unfold doWhileAt at h
  simp only at h
  have hb := (hr { stops := t.pc :: t.stops, tail := some t.pc, enter := 2, pc := t.pc, gas := t.gas }).goes
  split at h
  · cases h
  · rename_i m hm
    rw [hm] at hb
    split at h
    · cases h
    · rename_i g y n hg
      have hG := guardAt_guarded hu hg
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .after (.doWhile hb (hc.1 ▸ hG)) (hr _)
      · split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact .after (.doWhile hb (hc.1 ▸ hG.flip)) (hr _)
        · cases h

theorem loopAt_ok {t : Task} {r : Region} (h : loopAt p indeg f rec t = .ok r) : r.Ok p t.pc := by
  unfold loopAt at h
  split at h
  · rename_i hw; cases h; exact whileAt_ok hu hr hw
  · rename_i gas _; exact doWhileAt_ok (t := { t with gas }) hu hr h

omit hr in
theorem region_ok : ∀ (f : Nat) (t : Task), (region p indeg f t).Ok p t.pc
  | 0, _ => rfl
  | f + 1, t => by
    unfold region
    split
    · rfl
    · split
      · rfl
      · simp only
        split
        · exact plain_ok hu (region_ok f) { t with gas := t.gas - 1 }
        · split
          · rename_i h; exact loopAt_ok (t := { t with gas := t.gas - 1 }) hu (region_ok f) h
          · split
            · rfl
            · rename_i gas _ _; exact plain_ok hu (region_ok f) { t with stops := t.pc :: t.stops, gas }

end

/-! ## Dispatch -/

/-- A free guard on the scratch register. -/
theorem scratch_block {q : SbpfCfgProg} (hq : q.Progress) {b : SbpfBlock} (hb : q.block? b.label = some b) {g : SbpfGuard}
    (h1 : b.body = []) (h2 : b.cost = 0) {u v : Nat} (h3 : b.term = g.term u v) {t : SbpfState} (ht : t.status = 0) :
    q.final b.label t = q.final (lab (if g.holds t then u else v)) t := by
  have hr : runBody q b t = t := by
    obtain ⟨_, _, _, st⟩ := t
    simp only at ht; subst ht
    simp [runBody, h1, h2, charge]
  rw [SbpfCfgProg.final_block hq hb, hr, h3, guard_next]
  simp only [ht, ne_eq, not_true_eq_false, ite_false]

theorem imm_toNat {m : Nat} (h : m < 2 ^ 31) : ((BitVec.ofNat 32 m).signExtend 64) = BitVec.ofNat 64 m := by
  have hm : (BitVec.ofNat 32 m).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- The cases, each correct. -/
def CasesGo (p : JumpProg) (cs : List Case) : Prop := ∀ c ∈ cs, Goes p c.2.1 c.1 (Dyn c.2.2)

/-- `tree` finds the case of the index in `r11`. -/
theorem tree_step {q : SbpfCfgProg} (hq : Stands p q) (hs : p.code.size < 2 ^ 31) : ∀ (f : Nat) (cs : List Case), cs.length ≤ f →
    (cs.map (·.1)).Pairwise (· < ·) → (∀ c ∈ cs, c.1 < p.code.size) → CasesGo p cs → ∀ {l next h n : Nat},
    SbpfStmt.Placed q ((tree f (cs.map fun c => (c.1, c.2.1))).blocks l next h n) → ∀ {s t : SbpfState}, Eqv s t → s.status = 0 →
    ∀ c ∈ cs, t.regs scratch = BitVec.ofNat 64 c.1 → Step p q (Dyn c.2.2) c.2.1.paid c.1 s (lab l) (lab next) t := by
  intro f
  induction f with
  | zero =>
    intro cs hl _ _ _ l next h n _ s t _ _ c hc
    cases cs with
    | nil => cases hc
    | cons => simp at hl
  | succ f ih =>
    intro cs hl hsort hlt hgo l next h n hp s t hst hs0 c hc hreg
    match cs, hl, hsort, hlt, hgo, hp, hc with
    | [], _, _, _, _, _, hc => cases hc
    | [x], _, _, _, hgo, hp, hc =>
      obtain rfl := List.mem_singleton.mp hc
      exact (hgo c hc).run hq hp hst hs0
    | x :: y :: zs, hl, hsort, hlt, hgo, hp, hc =>
      generalize hcs : x :: y :: zs = cs at *
      have h2 : 2 ≤ cs.length := by rw [← hcs]; simp
      have ht : t.status = 0 := hst.status ▸ hs0
      -- the list in two halves
      have hsplit := List.take_append_drop (cs.length / 2) cs
      obtain ⟨m, ms, hm⟩ : ∃ m ms, cs.drop (cs.length / 2) = m :: ms := by
        cases hd : cs.drop (cs.length / 2) with
        | nil => have := congrArg List.length hd; simp at this; omega
        | cons m ms => exact ⟨m, ms, rfl⟩
      have htree : tree (f + 1) (cs.map fun c => (c.1, c.2.1)) =
          .ite { cond := .jlt, dst := scratch, src := .imm (.ofNat 32 m.1), cost := 0 }
            (tree f ((cs.take (cs.length / 2)).map fun c => (c.1, c.2.1))) (tree f ((cs.drop (cs.length / 2)).map fun c => (c.1, c.2.1))) := by
        rw [← hcs]
        simp only [List.map_cons, tree]
        rw [show ((x.1, x.2.1) :: (y.1, y.2.1) :: zs.map fun c => (c.1, c.2.1)) = cs.map fun c => (c.1, c.2.1) by rw [← hcs]; rfl]
        rw [hcs, List.length_map, ← List.map_drop, ← List.map_take, hm]
        rfl
      rw [htree] at hp
      simp only [SbpfStmt.blocks] at hp
      have hmem : m ∈ cs := List.mem_of_mem_drop (hm ▸ List.mem_cons_self ..)
      have hcs' : c ∈ cs.take (cs.length / 2) ∨ c ∈ cs.drop (cs.length / 2) := by rw [← List.mem_append, hsplit]; exact hc
      have hord : (∀ a ∈ cs.take (cs.length / 2), a.1 < m.1) ∧ ∀ a ∈ cs.drop (cs.length / 2), m.1 ≤ a.1 := by
        have h3 := hsort
        rw [← hsplit, List.map_append, List.pairwise_append] at h3
        refine ⟨fun a ha => h3.2.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩) _ (List.mem_map.mpr ⟨m, hm ▸ List.mem_cons_self .., rfl⟩), fun a ha => ?_⟩
        have h4 := h3.2.1
        rw [hm, List.map_cons, List.pairwise_cons] at h4
        rw [hm] at ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (h4.1 _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      have holds : ({ cond := .jlt, dst := scratch, src := .imm (.ofNat 32 m.1), cost := 0 } : SbpfGuard).holds t = decide (c.1 < m.1) := by
        have h3 := hlt m hmem
        have h4 := hlt c hc
        simp only [SbpfGuard.holds, evalCond, hreg, SbpfSrc.val, imm_toNat (show m.1 < 2 ^ 31 by omega), BitVec.ult, BitVec.toNat_ofNat, beq_true]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hb := scratch_block (g := { cond := .jlt, dst := scratch, src := .imm (.ofNat 32 m.1), cost := 0 }) (u := n) (v := n + 1)
        hq.progress (hp _ (List.mem_cons_self ..)) rfl rfl rfl ht
      rw [holds] at hb
      have hmerge := hp { label := lab (n + 2), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp)
      have sub : ∀ {bs : List Case}, bs.Sublist cs → (bs.map (·.1)).Pairwise (· < ·) ∧ (∀ c ∈ bs, c.1 < p.code.size) ∧ CasesGo p bs :=
        fun hsub => ⟨hsort.sublist (hsub.map _), fun c hc => hlt c (hsub.subset hc), fun c hc => hgo c (hsub.subset hc)⟩
      have ta := sub (List.take_sublist (cs.length / 2) cs)
      have tb := sub (List.drop_sublist (cs.length / 2) cs)
      rcases hcs' with hc' | hc'
      · have h3 := hord.1 c hc'
        simp only [h3, decide_true, ite_true] at hb
        have pa : SbpfStmt.Placed q ((tree f ((cs.take (cs.length / 2)).map fun c => (c.1, c.2.1))).blocks n (n + 2) (h + 1)
            (n + 3)) := fun x hx => hp x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        have := ih _ (by simp only [List.length_take]; omega) ta.1 ta.2.1 ta.2.2 pa hst hs0 c hc' hreg
        exact (this.merge hq hmerge rfl rfl rfl id).before rfl hb (Nat.le_refl _) .inr
      · have h3 : ¬ c.1 < m.1 := Nat.not_lt.mpr (hord.2 c hc')
        simp only [h3, decide_false, Bool.false_eq_true, ite_false] at hb
        have pb : SbpfStmt.Placed q ((tree f ((cs.drop (cs.length / 2)).map fun c => (c.1, c.2.1))).blocks (n + 1) (n + 2) (h + 1)
            (n + 3 + (tree f ((cs.take (cs.length / 2)).map fun c => (c.1, c.2.1))).size)) := fun x hx =>
          hp x (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hx)))
        have := ih _ (by simp only [List.length_drop]; omega) tb.1 tb.2.1 tb.2.2 pb hst hs0 c hc' hreg
        exact (this.merge hq hmerge rfl rfl rfl id).before rfl hb (Nat.le_refl _) .inr

theorem casesOk_spec {cs : List Case} (h : casesOk p cs = true) : (cs.map (·.1)).Pairwise (· < ·) ∧ 0 ∈ cs.map (·.1) ∧
    ∀ c ∈ cs, c.1 < p.code.size ∧ c.2.1.paid = true ∧ c.2.1.ok = true ∧ ∀ m ∈ c.2.2, m = p.code.size ∨ m ∈ cs.map (·.1) := by
  simp only [casesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, fun c hc => ⟨(h.2 c hc).1.1.1, (h.2 c hc).1.1.2, (h.2 c hc).1.2, (h.2 c hc).2⟩⟩

/-- **The dispatch loop does what the program does.** -/
theorem dispatch_goes (hs : p.code.size < 2 ^ 31) {cs : List Case} (hc : casesOk p cs = true) (hgo : CasesGo p cs) :
    Goes p (dispatch p (cs.map fun c => (c.1, c.2.1))) 0 (At p.code.size) := by
  obtain ⟨h1, h2, h3⟩ := casesOk_spec hc
  constructor
  intro q hq l next h k hp s t hst hs0
  simp only [dispatch] at hp
  generalize hg : ({ cond := .jne, dst := scratch, src := .imm (.ofNat 32 p.code.size), cost := 0 } : SbpfGuard) = g at hp
  generalize hT : tree (cs.map fun c => (c.1, c.2.1)).length (cs.map fun c => (c.1, c.2.1)) = T at hp
  rw [List.length_map] at hT
  simp only [SbpfStmt.blocks] at hp
  have hstart := (Goes.setPc (p := p) (e := 0) (m := 0) (fun _ _ => rfl)).run hq (l := l) (next := k)
    (fun x hx => hp x (List.mem_append_left _ hx)) hst hs0
  -- the loop, whose labels start at `j`
  generalize hj : k + 1 + (setPc 0).size = j at hp
  generalize htop : (if g.cost = 0 then max (T.hops 0) (h + 1) + 1 else 0) = top at hp
  have b1 := hp { label := lab k, term := .jmp (lab j), cost := 0, hops := top + 1 } (by simp)
  have b2 := hp { label := lab j, merge := .loopMerge (lab (j + 3)) (lab (j + 2)), body := g.pre, term := g.term (j + 1) (j + 3), cost := g.cost, hops := top } (by simp)
  have b3 := hp { label := lab (j + 2), term := .jmp (lab j), cost := 0, hops := top + 1 } (by simp)
  have b4 := hp { label := lab (j + 3), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp)
  have pT : SbpfStmt.Placed q (T.blocks (j + 1) (j + 2) (top + 1) (j + 4)) := fun x hx => hp x (by simp [hx])
  have key : ∀ N, ∀ m, (m = p.code.size ∨ m ∈ cs.map (·.1)) → ∀ s t : SbpfState, s.cu.toNat < N → Eqv s t → s.status = 0 →
      t.regs scratch = BitVec.ofNat 64 m → Step p q (At p.code.size) false m s (lab j) (lab next) t := by
    intro N
    induction N with
    | zero => intro m _ s t h; omega
    | succ N ih =>
      intro m hm s t hN hst hs0 hreg
      have ht : t.status = 0 := hst.status ▸ hs0
      have hle : m ≤ p.code.size := by
        rcases hm with rfl | hm
        · exact Nat.le_refl _
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm; exact Nat.le_of_lt (h3 c hc).1
      have hb := scratch_block hq.progress b2 (by rw [← hg]) (by rw [← hg]) rfl ht
      have holds : g.holds t = decide (m ≠ p.code.size) := by
        rw [← hg]
        simp only [SbpfGuard.holds, evalCond, hreg, SbpfSrc.val, imm_toNat hs, beq_true, bne]
        rw [Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
        refine not_congr ⟨fun e => ?_, fun e => by rw [e]⟩
        have := congrArg BitVec.toNat e
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      rw [holds] at hb
      by_cases he : m = p.code.size
      · subst he
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at hb
        exact .inl ⟨_, s, t, rfl, hs0, hst, rfl, hb.trans (SbpfCfgProg.final_free hq.progress b4 rfl rfl rfl ht), Nat.le_refl _, fun h => by cases h⟩
      · simp only [ne_eq, he, not_false_eq_true, decide_true, ite_true] at hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hm.resolve_left he)
        obtain ⟨-, k2, -, k4⟩ := h3 c hc
        have hb : q.final (lab j) t = q.final (lab (j + 1)) t := hb
        rcases tree_step hq hs cs.length cs (Nat.le_refl _) h1 (fun c hc => (h3 c hc).1) hgo (hT ▸ pT) hst hs0 c hc hreg with
          ⟨m', s', t', ⟨g0, g0'⟩, g1, g2, g3, g4, g5, g6⟩ | g1
        · have := g6 k2
          exact (ih m' (k4 m' g0) s' t' (by omega) g2 g1 g0').before g3
            ((hb.trans g4).trans (SbpfCfgProg.final_free hq.progress b3 rfl rfl rfl (g2.status ▸ g1))) (by omega) fun h => by cases h
        · right; rw [hb]; exact g1
  have hpaid : (dispatch p (cs.map fun c => (c.1, c.2.1))).paid = false := rfl
  rw [hpaid]
  rcases hstart with ⟨m, s', t', ⟨g0, g0'⟩, g1, g2, g3, g4, g5, -⟩ | g1
  · obtain rfl := List.mem_singleton.mp g0
    exact (key _ 0 (.inr h2) s' t' (Nat.lt_succ_self _) g2 g1 g0').before g3
      (g4.trans (SbpfCfgProg.final_free hq.progress b1 rfl rfl rfl (g2.status ▸ g1))) g5 fun h => by cases h
  · exact .inr g1

theorem tree_ok : ∀ (f : Nat) (xs : List (Nat × SbpfStmt)), xs.length ≤ f → (∀ x ∈ xs, x.2.ok = true ∧ x.2.paid = true) →
    (tree f xs).ok = true ∧ (xs ≠ [] → (tree f xs).paid = true)
  | f, [], _, _ => by cases f <;> exact ⟨by simp [tree, SbpfStmt.ok], fun h => absurd rfl h⟩
  | f, [x], _, h => by cases f <;> exact ⟨(h x (by simp)).1, fun _ => (h x (by simp)).2⟩
  | 0, _ :: _ :: _, hl, _ => by simp at hl
  | f + 1, x :: y :: zs, hl, h => by
    have ha := tree_ok f ((x :: y :: zs).take ((x :: y :: zs).length / 2)) (by simp only [List.length_take, List.length_cons] at hl ⊢; omega)
      fun x hx => h x (List.mem_of_mem_take hx)
    have hb := tree_ok f ((x :: y :: zs).drop ((x :: y :: zs).length / 2)) (by simp only [List.length_drop, List.length_cons] at hl ⊢; omega)
      fun x hx => h x (List.mem_of_mem_drop hx)
    have na : (x :: y :: zs).take ((x :: y :: zs).length / 2) ≠ [] := by
      intro e; have := congrArg List.length e; simp at this; omega
    have nb : (x :: y :: zs).drop ((x :: y :: zs).length / 2) ≠ [] := by
      intro e; have := congrArg List.length e; simp at this; omega
    refine ⟨?_, fun _ => ?_⟩
    · simp only [tree, SbpfStmt.ok, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.two_pow_pos 64, ha.1⟩, hb.1⟩
    · simp only [tree, SbpfStmt.paid, ha.2 na, hb.2 nb, Bool.and_self, Bool.or_true]

theorem dispatch_ok {cs : List Case} (hc : casesOk p cs = true) : (dispatch p (cs.map fun c => (c.1, c.2.1))).ok = true := by
  obtain ⟨-, h2, h3⟩ := casesOk_spec hc
  have ht := tree_ok _ (cs.map fun c => (c.1, c.2.1)) (Nat.le_refl _) (by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact ⟨(h3 c hc).2.2.1, (h3 c hc).2.1⟩)
  have hne : (cs.map fun c => (c.1, c.2.1)) ≠ [] := by
    intro e; rw [List.map_eq_nil_iff] at e; rw [e] at h2; cases h2
  simp only [dispatch, setPc, SbpfStmt.ok, ht.1, ht.2 hne, Bool.and_true, Bool.or_true]
  simp

/-! ## The cases -/

theorem insert_mem {c d : Case} : ∀ {cs : List Case}, d ∈ Case.insert c cs → d = c ∨ d ∈ cs
  | [], h => by simp only [Case.insert, List.mem_singleton] at h; exact .inl h
  | e :: cs, h => by
    unfold Case.insert at h
    split at h
    · simpa using h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self ..)
      · exact (insert_mem h).imp_right (List.mem_cons_of_mem _)

theorem collect_go {build : Nat → SbpfStmt × List Nat} (hb : ∀ x, Goes p (build x).1 x (Dyn (build x).2)) :
    ∀ (f : Nat) (todo : List Nat) (cs : List Case), CasesGo p cs → CasesGo p (collect p build f todo cs)
  | 0, _, _, h => by unfold collect; exact h
  | _ + 1, [], _, h => by unfold collect; exact h
  | f + 1, x :: todo, cs, h => by
    unfold collect
    split
    · exact collect_go hb f _ _ h
    · refine collect_go hb f _ _ fun c hc => ?_
      rcases insert_mem hc with rfl | hc
      · exact hb x
      · exact h c hc

section
variable (hu : ∀ i ∈ p.code.toList, i.user = true)
include hu

theorem single_goes (x : Nat) : Goes p (single p x).1 x (Dyn (single p x).2) := by
  unfold single
  split
  · rename_i g y n hg
    refine .ite (guardAt_guarded hu hg) ((Goes.setPc fun s _ => final_cap _ s).mono fun _ _ h => ?_)
      ((Goes.setPc fun s _ => final_cap _ s).mono fun _ _ h => ?_)
    · exact ⟨by have := List.mem_singleton.mp h.1; simp [this], h.2⟩
    · exact ⟨by have := List.mem_singleton.mp h.1; simp [this], h.2⟩
  · exact .seq (.code (chunk_straight hu _ 1 x)) (.setPc fun s _ => final_cap _ s)

end

theorem cap_le (m : Nat) : cap p m ≤ p.code.size := by unfold cap; split <;> omega

theorem single_static {x : Nat} (hx : x < p.code.size) : (single p x).1.paid = true ∧ (single p x).1.ok = true ∧
    ∀ m ∈ (single p x).2, m ≤ p.code.size := by
  have hc : (chunk p (fun _ => true) 1 x).2.1 ≤ 1 := by
    unfold chunk; split <;> simp
  unfold single
  split
  · rename_i g y n hg
    have hcost : g.cost ≠ 0 ∧ g.cost ≤ 2 := by
      unfold guardAt at hg
      simp only at hg
      split at hg
      · split at hg
        · cases hg; exact ⟨Nat.succ_ne_zero _, by simp only; omega⟩
        · cases hg
      · cases hg
    refine ⟨by simp [SbpfStmt.paid, hcost.1], ?_, ?_⟩
    · simp only [SbpfStmt.ok, setPc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by decide⟩, by decide⟩
    · intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact cap_le _
  · rename_i hg
    have h1 : (chunk p (fun _ => true) 1 x).2.1 ≠ 0 := by
      unfold guardAt at hg
      cases hi : p.code[x]'hx with
      | jcc c d s t =>
        have hget : p.code[x]? = some (.jcc c d s t) := by rw [Array.getElem?_eq_getElem hx, hi]
        simp only [chunk, hget, List.all_nil, decide_true, Bool.true_or, Bool.and_self, ite_true] at hg
        cases hg
      | _ =>
        have hget := Array.getElem?_eq_getElem hx
        rw [hi] at hget
        simp only [chunk, hget, Bool.or_true, ite_true]
        exact Nat.one_ne_zero
    refine ⟨by simp [SbpfStmt.paid, h1], ?_, ?_⟩
    · simp only [SbpfStmt.ok, setPc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by decide⟩
    · intro m hm
      obtain rfl := List.mem_singleton.mp hm; exact cap_le _

/-- One case for each index always fits together. -/
theorem allCases_ok (hn : p.code.size ≠ 0) : casesOk p (allCases p) = true := by
  have hk : (allCases p).map (·.1) = List.range p.code.size := by
    simp only [allCases, List.map_map]
    exact (List.map_congr_left fun x _ => rfl).trans (List.map_id _)
  simp only [casesOk, hk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.mem_range]
  refine ⟨⟨List.pairwise_lt_range, by omega⟩, fun c hc => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range] at hx
  obtain ⟨h1, h2, h3⟩ := single_static hx
  exact ⟨⟨⟨hx, h1⟩, h2⟩, fun m hm => by have := h3 m hm; omega⟩

/-! ## The whole -/

theorem structurize_spec (hu : ∀ i ∈ p.code.toList, i.user = true) (hs : p.code.size < 2 ^ 31) :
    Goes p (structurize p) 0 (At p.code.size) ∧ (structurize p).ok = true := by
  have hr := fun f (t : Task) => region_ok (indeg := fun i => (indegrees p).getD i 0) hu f t
  unfold structurize
  simp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := (hr (4 * p.code.size + 8) { pc := 0, enter := 1, gas := 32 * p.code.size + 256 }).goes
    rw [hc.1.1] at this
    exact ⟨this, hc.1.2⟩
  · rename_i hc
    have hn : p.code.size ≠ 0 := by
      intro h0
      apply hc
      unfold region
      simp [h0, stay, Region.code, SbpfStmt.ok, Small, SbpfStmt.size, SbpfStmt.insns]
    split
    · rename_i hcs
      have hcs := (Bool.and_eq_true _ _ ▸ hcs).1
      exact ⟨dispatch_goes hs hcs (collect_go (fun x => (hr _ { pc := x, enter := 1, gas := 1024 }).dyn) _ _ _ fun c hc => by cases hc),
        dispatch_ok hcs⟩
    · have hall := allCases_ok hn
      refine ⟨dispatch_goes hs hall fun c hc => ?_, dispatch_ok hall⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
      exact single_goes hu x

/-- The structured program can be compiled, if the ids of its shader fit into 32 bits. -/
theorem structurizeSbpf_runnable (hu : ∀ i ∈ p.code.toList, i.user = true) (hs : p.code.size < 2 ^ 31)
    (hids : idBound (structurizeSbpf p) ≤ 2 ^ 32) (hw : (structurizeSbpf p).fields * 32 < 2 ^ 32) : (structurizeSbpf p).Runnable :=
  SbpfStmt.toProg_runnable (structurize_spec hu hs).2 (by decide) hids hw

/-- **Structurizing preserves what a program does**, whatever its jumps. A lane that runs the structured program ends as
one that runs the flat program: with the same status, and unless it ran out of units with the same registers, window and
units. -/
theorem structurize_refines (hu : ∀ i ∈ p.code.toList, i.user = true) (hs : p.code.size < 2 ^ 31)
    (hids : idBound (structurizeSbpf p) ≤ 2 ^ 32) (hw : (structurizeSbpf p).fields * 32 < 2 ^ 32) (s : SbpfInit) :
    Agree (p.eval s) (eval (structurizeSbpf p) s) := by
  have hrun := structurizeSbpf_runnable hu hs hids hw
  have hsize := Nat.le_trans (SbpfStmt.size_le_ids (s := structurize p) (w := p.memWords) (base := p.memBase) (ec := 0) (sw := p.spillWords)) hids
  have hpl := SbpfStmt.toProg_placed (w := p.memWords) (base := p.memBase) (ec := 0) (sw := p.spillWords) hsize
  have hq : Stands p (structurizeSbpf p) := ⟨rfl, rfl, rfl, hrun.free⟩
  have hentry : (structurizeSbpf p).entry = lab 1 := SbpfStmt.toProg_entry
  have he : eval (structurizeSbpf p) s = (structurizeSbpf p).final (lab 1) s := by unfold eval SbpfCfgProg.final; rw [hentry]
  rw [he]
  have refl : ∀ s, Eqv s s := fun s => ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  by_cases h0 : s.status = 0
  · rcases (structurize_spec hu hs).1.run hq (l := 1) (next := 2) (h := 0) (n := 3) (fun b hb => hpl b (List.mem_append_left _ hb)) (refl s) h0 with
      ⟨m, s', t', rfl, h1, h2, h3, h4, -⟩ | h
    · have hx := hpl { label := lab 2, term := .exit, cost := 0 } (List.mem_append_right _ (List.mem_singleton_self _))
      have ht : t'.status = 0 := h2.status ▸ h1
      have hr : ∀ b : SbpfBlock, b.body = [] → b.cost = 0 → runBody (structurizeSbpf p) b t' = t' := by
        intro b e1 e2
        obtain ⟨_, _, _, st⟩ := t'
        simp only at ht; subst ht
        simp [runBody, e1, e2, charge]
      have h5 : (structurizeSbpf p).final (lab 2) t' = t' := by
        refine (SbpfCfgProg.final_block hq.progress hx t').trans ?_
        rw [hr _ rfl rfl]
        simp only [ht, SbpfTerm.next, ne_eq, not_true_eq_false, ite_false]
      show Agree (p.final 0 s) _
      rw [h3, h4, h5, JumpProg.final_end (Nat.le_refl _)]
      exact h2.agree
    · exact h
  · -- a stopped lane does nothing
    have e1 : p.eval s = s := by
      unfold JumpProg.eval JumpProg.final JumpProg.runFuel
      split
      · rfl
      · simp only [ne_eq, h0, not_false_eq_true, ite_true]
    have e2 : (structurizeSbpf p).final (lab 1) s = s := by
      unfold SbpfCfgProg.final runFrom
      split
      · rfl
      · rw [runBody_stopped h0]; simp only [ne_eq, h0, not_false_eq_true, ite_true]
    rw [e1, e2]; exact (refl s).agree

#leanspv_verify_axioms structurizeSbpf_runnable
#leanspv_verify_axioms structurize_refines

end LeanSpv.Sbpf
