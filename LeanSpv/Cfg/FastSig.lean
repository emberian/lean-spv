import LeanSpv.Cfg.FastFacts

/-!
# The constructs around a block (`LeanSpv.Cfg.FastSig`)

`Facts.sig`, `Facts.above`, `Facts.outer` and `Facts.inner` in terms of the constructs that `Rules.mkCtx` tabulates.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Core.Bits

attribute [-instance] UInt32.instDecidableForall UInt32.instDecidableExists

variable {ι : Type} {g : Fn ι} {p : Id → Nat} {d : DomRel}

namespace Rules

/-- The headers and blocks of the four families of constructs. -/
def family (g : Fn ι) (d : DomRel) (k : Nat) : List Id × (Id → Id → Bool) := match k with
  | 0 => (loops g d, loopConstruct g d)
  | 1 => ((headers g d).filter (isSel g), selectionConstruct g d)
  | 2 => (conts g d, continueConstruct g d)
  | 3 => (caseTargets g d, caseConstruct g d)
  | _ => ([], fun _ _ => false)

/-- `b` is in the construct of family `c.1` that `c.2` heads. -/
def InC (g : Fn ι) (d : DomRel) (c : Nat × Id) (b : Id) : Prop := c.2 ∈ (family g d c.1).1 ∧ b ∈ R g d ∧ (family g d c.1).2 c.2 b = true

theorem loopC_iff {h b : Id} : (mkCtx g d).loopC h b = true ↔ InC g d (0, h) b := by
  simp only [Ctx.loopC, mkCtx, lookup_map, List.mem_filter, InC, family]
theorem selC_iff {h b : Id} : (mkCtx g d).selC h b = true ↔ InC g d (1, h) b := by
  simp only [Ctx.selC, mkCtx, lookup_map, List.mem_filter, InC, family]
theorem contC_iff {h b : Id} : (mkCtx g d).contC h b = true ↔ InC g d (2, h) b := by
  simp only [Ctx.contC, mkCtx, lookup_map, List.mem_filter, InC, family, List.mem_eraseDups]
theorem caseC_iff {h b : Id} : (mkCtx g d).caseC h b = true ↔ InC g d (3, h) b := by
  simp only [Ctx.caseC, mkCtx, lookup_map, List.mem_filter, InC, family, List.mem_eraseDups]

theorem mem_constructsAt {a : Id} {l : List Id} : l ∈ constructsAt (mkCtx g d) a ↔
    ∃ k < 4, a ∈ (family g d k).1 ∧ l = (R g d).filter ((family g d k).2 a) := by
  simp only [constructsAt, mkCtx, List.filter_append, List.map_append, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro (((⟨_, ⟨⟨h, h1, rfl⟩, h2⟩, h3⟩ | ⟨_, ⟨⟨h, h1, rfl⟩, h2⟩, h3⟩) | ⟨_, ⟨⟨h, h1, rfl⟩, h2⟩, h3⟩) | ⟨_, ⟨⟨h, h1, rfl⟩, h2⟩, h3⟩) <;>
      (dsimp only at h2 h3; subst h2; subst h3)
    · exact ⟨0, by omega, h1, rfl⟩
    · exact ⟨1, by omega, by simpa [family] using h1, rfl⟩
    · exact ⟨2, by omega, by simpa [family] using h1, rfl⟩
    · exact ⟨3, by omega, by simpa [family] using h1, rfl⟩
  · rintro ⟨k, hk, h1, rfl⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl ⟨_, ⟨⟨a, h1, rfl⟩, rfl⟩, rfl⟩))
    · exact .inl (.inl (.inr ⟨_, ⟨⟨a, by simpa [family] using h1, rfl⟩, rfl⟩, rfl⟩))
    · exact .inl (.inr ⟨_, ⟨⟨a, by simpa [family] using h1, rfl⟩, rfl⟩, rfl⟩)
    · exact .inr ⟨_, ⟨⟨a, by simpa [family] using h1, rfl⟩, rfl⟩, rfl⟩

theorem InC.lt {c : Nat × Id} {b : Id} (h : InC g d c b) : c.1 < 4 := by
  obtain ⟨k, a⟩ := c
  unfold InC family at h
  match k, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => all_goals simp
  | k + 4, h => simp at h

theorem mem_constructHeaders {a : Id} : a ∈ (mkCtx g d).constructHeaders ↔
    a ∈ R g d ∧ (a ∈ headers g d ∨ a ∈ conts g d ∨ a ∈ caseTargets g d) := by
  simp [mkCtx, or_assoc]

theorem continueConstruct_iff {c b : Id} : continueConstruct g d c b = true ↔
    d.sdom c b = true ∧ ∃ h ∈ loops g d, g.contOf h = some c ∧ ∃ e ∈ R g d, backEdge g d e h = true ∧ d.spdom e b = true := by
  simp [continueConstruct, isContOf]

theorem caseConstruct_iff {t b : Id} : caseConstruct g d t b = true ↔
    d.sdom t b = true ∧ ∃ s ∈ switches g d, t ∈ cases g s ∧ mergeDom g d s b = false := by
  simp only [caseConstruct, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.not_eq_true']

end Rules

open Rules

namespace Numbered

variable (H : Numbered g p) (hd : d.Correct g) (h1 : OneBack g p d)
include hd

theorem family_reach {c : Nat × Id} {b : Id} (h : InC g d c b) : c.2 ∈ R g d ∧ b ∈ R g d := by
  refine ⟨?_, h.2.1⟩
  have hlt := h.lt
  obtain ⟨k, a⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp only at hlt; omega
  have hs : d.sdom a b = true := by
    rcases this with rfl | rfl | rfl | rfl <;> simp only [family] at h3
    · simp only [loopConstruct, Bool.and_eq_true] at h3; exact h3.1.1.2
    · simp only [selectionConstruct, Bool.and_eq_true] at h3; exact h3.1.2
    · exact (continueConstruct_iff.mp h3).1
    · exact (caseConstruct_iff.mp h3).1
  have := hd.reach_of_sdom hs
  exact mem_R.mpr ⟨this.2.2, this.1⟩

include H h1

/-- The signature of a reachable block. -/
theorem around_rep {b : Id} (hb : b ∈ R g d) : Rep (fun c : Nat × Id => c.2 ∈ g.labels) (inPart (g.blocks.length + 1) p)
    (Facts.around (g.blocks.length + 1) (factsOf g p).loops (factsOf g p).sels (factsOf g p).cases (factsOf g p).contOf
      (factsOf g p).contInv (factsOf g p).owners (at0 (factsOf g p).dom (p b)) (at0 (factsOf g p).post (p b)))
    fun c => InC g d c b := by
  have hbL := mem_labels hb
  have hr := (mem_R.mp hb).2
  have hD := H.part0_rep hd hbL hr
  have hM := H.part1_rep hd hbL hr
  have hL := H.loops_rep hd
  -- the loops with `b` between continue target and back edge
  have hK : Rep (· ∈ g.labels) p (part (g.blocks.length + 1) 2 (at0 (factsOf g p).dom (p b)) &&& (factsOf g p).loops &&&
      diff (part (g.blocks.length + 1) 0 (at0 (factsOf g p).post (p b))) (part (g.blocks.length + 1) 1 (at0 (factsOf g p).post (p b))))
      fun h => h ∈ loops g d ∧ (∃ c, g.contOf h = some c ∧ d.sdom c b = true) ∧ ∃ e ∈ R g d, backEdge g d e h = true ∧ d.spdom e b = true := by
    intro i
    rw [Nat.testBit_and, Bool.and_eq_true, ((H.part2_rep hd hbL hr).and hL H.inj) i, testBit_diff, testBit_part, testBit_part]
    have key : ∀ h ∈ loops g d, ((decide (p h < g.blocks.length + 1) && (at0 (factsOf g p).post (p b)).testBit (0 * (g.blocks.length + 1) + p h) &&
        !(decide (p h < g.blocks.length + 1) && (at0 (factsOf g p).post (p b)).testBit (1 * (g.blocks.length + 1) + p h))) = true ↔
        ∃ e ∈ R g d, backEdge g d e h = true ∧ d.spdom e b = true) := by
      intro h hh
      obtain ⟨e, he, -, h6⟩ := H.back_unique hd h1 hh
      have h7 := H.spdom_eq hd h1 hh he ((h6 e he).mpr rfl) hbL
      rw [decide_eq_true (H.lt' h (mem_labels (mem_loops.mp hh).1)), Bool.true_and, Bool.true_and, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      change (factsOf g p).spdom (p h) (p b) = true ↔ _
      rw [h7]
      exact ⟨fun h => ⟨e, he, (h6 e he).mpr rfl, h⟩, fun ⟨e', h2, h3, h4⟩ => (h6 e' h2).mp h3 ▸ h4⟩
    constructor
    · rintro ⟨⟨h, hh, rfl, h2, h3⟩, h4⟩; exact ⟨h, hh, rfl, h3, h2, (key h h3).mp h4⟩
    · rintro ⟨h, hh, rfl, h3, h2, h4⟩; exact ⟨⟨h, hh, rfl, h2, h3⟩, (key h h3).mpr h4⟩
  have hkill := hK.bind (f := fun h => at0 (factsOf g p).contInv (at0 (factsOf g p).contOf h)) (dom' := (· ∈ g.labels)) (p' := p)
    (R := fun h h' => g.contOf h' = g.contOf h) (fun h hh hP => by
      obtain ⟨-, ⟨c, hc, -⟩, -⟩ := hP
      rw [H.contOf_at hh hc, hc]
      exact H.contInv_rep (H.cont_mem hh hc))
  have hcont := image_rep (L' := (· ∈ g.labels)) (q' := p) (f := at0 (factsOf g p).contOf) (r := fun h => (g.contOf h).getD 0) hK (fun h hh hP => by
    obtain ⟨-, ⟨c, hc, -⟩, -⟩ := hP
    simp only [hc, Option.getD_some]
    exact ⟨H.cont_mem hh hc, H.contOf_at hh hc⟩)
  have hcase := keepIf_rep (f := fun t => !none? (diff (at0 (factsOf g p).owners t) (part (g.blocks.length + 1) 1 (at0 (factsOf g p).dom (p b)))))
    (hD.and (H.cases_rep hd) H.inj)
  have hloop := ((hD.and hL H.inj).diff hM H.inj).diff hkill H.inj
  have hsel := (hD.and (H.sels_rep hd) H.inj).diff hM H.inj
  have s0 := Rep.shift (g.blocks.length + 1) 0 hloop
  have s1 := Rep.shift (g.blocks.length + 1) 1 hsel
  rw [Nat.zero_mul, Nat.shiftLeft_zero] at s0
  rw [Nat.one_mul] at s1
  refine (((s0.or s1).or (Rep.shift (g.blocks.length + 1) 2 hcont)).or (Rep.shift (g.blocks.length + 1) 3 hcase)).congr ?_
  rintro ⟨k, a⟩ ha
  dsimp only at ha ⊢
  -- each family on its own
  have e0 : (((d.sdom a b = true ∧ a ∈ loops g d) ∧ ¬ mergeDom g d a b = true) ∧ ¬ ∃ h, h ∈ g.labels ∧ (h ∈ loops g d ∧
      (∃ c, g.contOf h = some c ∧ d.sdom c b = true) ∧ ∃ e ∈ R g d, backEdge g d e h = true ∧ d.spdom e b = true) ∧ g.contOf a = g.contOf h) ↔ InC g d (0, a) b := by
    simp only [InC, family, loopConstruct, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
    constructor
    · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩
      obtain ⟨h6, c, hc⟩ := mem_loops.mp h3
      refine ⟨h3, hb, ⟨⟨by simp [isLoop, hc], h2⟩, h4⟩, fun h7 => h5 ?_⟩
      rw [hc] at h7
      obtain ⟨h8, h, h9, h10, h11⟩ := continueConstruct_iff.mp h7
      exact ⟨h, mem_labels (mem_loops.mp h9).1, ⟨h9, ⟨c, h10, h8⟩, h11⟩, by rw [hc, h10]⟩
    · rintro ⟨h3, -, ⟨⟨-, h2⟩, h4⟩, h5⟩
      refine ⟨⟨⟨h2, h3⟩, h4⟩, ?_⟩
      rintro ⟨h, _, ⟨h9, ⟨c, h10, h8⟩, h11⟩, h12⟩
      rw [h12, h10] at h5
      exact h5 (continueConstruct_iff.mpr ⟨h8, h, h9, h10, h11⟩)
  have e1 : ((d.sdom a b = true ∧ a ∈ headers g d ∧ isSel g a = true) ∧ ¬ mergeDom g d a b = true) ↔ InC g d (1, a) b := by
    simp only [InC, family, selectionConstruct, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.mem_filter]
    constructor
    · rintro ⟨⟨h2, h3, h4⟩, h5⟩; exact ⟨⟨h3, h4⟩, hb, ⟨h4, h2⟩, h5⟩
    · rintro ⟨⟨h3, h4⟩, -, ⟨-, h2⟩, h5⟩; exact ⟨⟨h2, h3, h4⟩, h5⟩
  have e2 : (∃ h, h ∈ g.labels ∧ (h ∈ loops g d ∧
      (∃ c, g.contOf h = some c ∧ d.sdom c b = true) ∧ ∃ e ∈ R g d, backEdge g d e h = true ∧ d.spdom e b = true) ∧ a = (g.contOf h).getD 0) ↔ InC g d (2, a) b := by
    simp only [InC, family, continueConstruct_iff, mem_conts]
    constructor
    · rintro ⟨h, _, ⟨h9, ⟨c, h10, h8⟩, h11⟩, h12⟩
      rw [h10, Option.getD_some] at h12
      subst h12
      exact ⟨⟨h, h9, h10⟩, hb, h8, h, h9, h10, h11⟩
    · rintro ⟨-, -, h8, h, h9, h10, h11⟩
      exact ⟨h, mem_labels (mem_loops.mp h9).1, ⟨h9, ⟨a, h10, h8⟩, h11⟩, by rw [h10]; rfl⟩
  have e3 : ((d.sdom a b = true ∧ a ∈ caseTargets g d) ∧ (!none? (diff (at0 (factsOf g p).owners (p a)) (part (g.blocks.length + 1) 1 (at0 (factsOf g p).dom (p b))))) = true) ↔
      InC g d (3, a) b := by
    simp only [InC, family, caseConstruct_iff, none?, Bool.not_eq_true', beq_eq_false_iff_ne, ((H.owners_rep hd ha).diff hM H.inj).ne_zero]
    constructor
    · rintro ⟨⟨h2, h3⟩, s, _, ⟨h4, h5⟩, h6⟩; exact ⟨h3, hb, h2, s, h4, h5, by simpa using h6⟩
    · rintro ⟨h3, -, h2, s, h4, h5, h6⟩; exact ⟨⟨h2, h3⟩, s, mem_labels (mem_switches.mp h4).1, ⟨h4, h5⟩, by simp [h6]⟩
  rw [e0, e1, e2, e3]
  constructor
  · rintro (((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) <;> exact h
  · intro h
    have hlt := h.lt
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp only at hlt; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [h]

theorem sig_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (fun c : Nat × Id => c.2 ∈ g.labels) (inPart (g.blocks.length + 1) p) (at0 (factsOf g p).sig (p b)) fun c => InC g d c b := by
  have h2 : at0 (factsOf g p).sig (p b) = if (factsOf g p).reach.testBit (p b) = true then
      Facts.around (g.blocks.length + 1) (factsOf g p).loops (factsOf g p).sels (factsOf g p).cases (factsOf g p).contOf
        (factsOf g p).contInv (factsOf g p).owners (at0 (factsOf g p).dom (p b)) (at0 (factsOf g p).post (p b)) else 0 := by
    refine (H.table_at hb).trans ?_
    rw [force_eq]; rfl
  rw [h2]
  split
  · rename_i h; exact H.around_rep hd h1 (((H.R_rep hd).at_ H.inj hb).mp h)
  · rename_i h
    refine Rep.zero.congr fun c _ => ⟨False.elim, fun hc => h (((H.R_rep hd).at_ H.inj hb).mpr hc.2.1)⟩

end Numbered

/-! ## Intersections over the blocks of a construct -/

/-- The table after the blocks `done`. -/
def Common (sig : Nat → Nat) (done : List Nat) (t : Trie Nat) : Prop := ∀ k, match t.get? k with
  | none => ∀ x ∈ done, (sig x).testBit k = false
  | some r => (∃ x ∈ done, (sig x).testBit k = true) ∧ ∀ i, r.testBit i = true ↔ ∀ x ∈ done, (sig x).testBit k = true → (sig x).testBit i = true

theorem get?_meet (s : Nat) (k : Nat) : ∀ (l : List Nat) (t : Trie Nat), l.Nodup →
    (l.foldl (fun t k => match t.get? k with | none => set t k s | some r => force (r &&& s) (set t k)) t).get? k =
      if k ∈ l then some (match t.get? k with | none => s | some r => r &&& s) else t.get? k
  | [], t, _ => by simp
  | j :: l, t, hl => by
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, get?_meet s k l _ hl.2]
    by_cases hj : k = j
    · subst hj
      rw [ite_eq_right hl.1, ite_eq_left (List.mem_cons_self ..)]
      cases h : t.get? k <;> simp
    · have : (match t.get? j with | none => set t j s | some r => force (r &&& s) (set t j)).get? k = t.get? k := by
        cases t.get? j <;> simp [hj]
      rw [this]
      by_cases hk : k ∈ l <;> simp [hk, hj]

theorem common_spec (sig : Nat → Nat) : ∀ (xs done : List Nat) (t : Trie Nat), Common sig done t →
    Common sig (done ++ xs) (Facts.common sig xs t)
  | [], done, t, h => by simpa [Facts.common] using h
  | x :: xs, done, t, h => by
    have := common_spec sig xs (done ++ [x]) ((elems (sig x)).foldl (fun t k => match t.get? k with
      | none => set t k (sig x) | some r => force (r &&& sig x) (set t k)) t) fun k => ?_
    · rw [show done ++ x :: xs = done ++ [x] ++ xs by simp]; exact this
    · rw [get?_meet _ _ _ _ (nodup_elems _)]
      have hk := h k
      by_cases hm : (sig x).testBit k = true
      · rw [ite_eq_left (mem_elems.mpr hm)]
        cases ht : t.get? k with
        | none =>
          rw [ht] at hk
          dsimp only at hk ⊢
          refine ⟨⟨x, by simp, hm⟩, fun i => ⟨fun h2 y hy h3 => ?_, fun h2 => h2 x (by simp) hm⟩⟩
          rcases List.mem_append.mp hy with hy | hy
          · rw [hk y hy] at h3; cases h3
          · rw [List.mem_singleton.mp hy]; exact h2
        | some r =>
          rw [ht] at hk
          dsimp only at hk ⊢
          refine ⟨⟨x, by simp, hm⟩, fun i => ?_⟩
          rw [Nat.testBit_and, Bool.and_eq_true, hk.2 i]
          constructor
          · rintro ⟨h2, h3⟩ y hy h4
            rcases List.mem_append.mp hy with hy | hy
            · exact h2 y hy h4
            · rw [List.mem_singleton.mp hy]; exact h3
          · intro h2
            exact ⟨fun y hy => h2 y (by simp [hy]), h2 x (by simp) hm⟩
      · rw [ite_eq_right (fun h => hm (mem_elems.mp h))]
        cases ht : t.get? k with
        | none =>
          rw [ht] at hk
          dsimp only at hk ⊢
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hk y hy
          · rw [List.mem_singleton.mp hy]; simpa using hm
        | some r =>
          rw [ht] at hk
          dsimp only at hk ⊢
          obtain ⟨⟨y, hy, h2⟩, h3⟩ := hk
          refine ⟨⟨y, by simp [hy], h2⟩, fun i => (h3 i).trans ⟨fun h4 z hz h5 => ?_, fun h4 z hz => h4 z (by simp [hz])⟩⟩
          rcases List.mem_append.mp hz with hz | hz
          · exact h4 z hz h5
          · rw [List.mem_singleton.mp hz] at h5; exact absurd h5 hm

namespace Numbered

variable (H : Numbered g p) (hd : d.Correct g) (h1 : OneBack g p d)
include H hd h1

/-- The intersection of the signatures of the blocks of a construct: the constructs that include it. -/
theorem above_spec {c : Nat × Id} (hc : c.2 ∈ g.labels) : match (factsOf g p).above.get? (inPart (g.blocks.length + 1) p c) with
    | none => ∀ b, ¬ InC g d c b
    | some r => (∃ b, InC g d c b) ∧ Rep (fun c : Nat × Id => c.2 ∈ g.labels) (inPart (g.blocks.length + 1) p) r fun c' => ∀ b, InC g d c b → InC g d c' b := by
  have h2 := common_spec (at0 (factsOf g p).sig) (g.labels.map p) [] .leaf (fun k => by simp [Trie.get?]) (inPart (g.blocks.length + 1) p c)
  have h3 : (factsOf g p).above = Facts.common (at0 (factsOf g p).sig) (g.labels.map p) .leaf := by
    show Facts.common _ ((g.labels.map (nodeOf g p)).map (·.pos)) .leaf = _
    rw [List.map_map]; rfl
  have hin : ∀ b ∈ g.labels, (at0 (factsOf g p).sig (p b)).testBit (inPart (g.blocks.length + 1) p c) = true ↔ InC g d c b :=
    fun b hb => (H.sig_rep hd h1 hb).at_ (inPart_inj H.inj H.lt') hc
  rw [h3]
  rw [List.nil_append] at h2
  split at h2
  · intro b hb
    have hbL := mem_labels hb.2.1
    have := h2 (p b) (List.mem_map_of_mem hbL)
    rw [(hin b hbL).mpr hb] at this; cases this
  · obtain ⟨⟨_, hx, h5⟩, h6⟩ := h2
    obtain ⟨b, hbL, rfl⟩ := List.mem_map.mp hx
    have hb := (hin b hbL).mp h5
    refine ⟨⟨b, hb⟩, fun i => (h6 i).trans ⟨fun h7 => ?_, ?_⟩⟩
    · obtain ⟨c', hc', rfl, -⟩ := (H.sig_rep hd h1 hbL i).mp (h7 _ hx h5)
      refine ⟨c', hc', rfl, fun a ha => ?_⟩
      have haL := mem_labels ha.2.1
      exact ((H.sig_rep hd h1 haL).at_ (inPart_inj H.inj H.lt') hc').mp (h7 _ (List.mem_map_of_mem haL) ((hin a haL).mpr ha))
    · rintro ⟨c', hc', rfl, h7⟩ x hx h8
      obtain ⟨a, haL, rfl⟩ := List.mem_map.mp hx
      exact ((H.sig_rep hd h1 haL).at_ (inPart_inj H.inj H.lt') hc').mpr (h7 a ((hin a haL).mp h8))

omit H hd h1 in
theorem contains_iff {o i : Id} : Rules.contains (mkCtx g d) o i = true ↔
    if i ∈ (mkCtx g d).constructHeaders then ∃ k < 4, (∃ b, InC g d (k, i) b) ∧ ∃ j < 4, ∀ b, InC g d (k, i) b → InC g d (j, o) b
    else ∃ j < 4, InC g d (j, o) i := by
  have hne : ∀ (l : List Id), (!l.isEmpty) = true ↔ ∃ b, b ∈ l := by
    intro l; cases l <;> simp
  have hmem : ∀ {k : Nat} {a b : Id}, a ∈ (family g d k).1 → (b ∈ (R g d).filter ((family g d k).2 a) ↔ InC g d (k, a) b) := by
    intro k a b ha; simp [InC, ha]
  simp only [Rules.contains, List.any_eq_true, Bool.and_eq_true, hne, mem_constructsAt, List.contains_iff_mem]
  split
  · simp only [List.any_eq_true, Bool.and_eq_true, hne, mem_constructsAt, List.all_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨_, ⟨j, hj, ho, rfl⟩, -, _, ⟨k, hk, hi, rfl⟩, ⟨b, hb⟩, h2⟩
      exact ⟨k, hk, ⟨b, (hmem hi).mp hb⟩, j, hj, fun a ha => (hmem ho).mp (h2 a ((hmem hi).mpr ha))⟩
    · rintro ⟨k, hk, ⟨b, hb⟩, j, hj, h2⟩
      have ho := (h2 b hb).1
      exact ⟨_, ⟨j, hj, ho, rfl⟩, ⟨b, (hmem ho).mpr (h2 b hb)⟩, _, ⟨k, hk, hb.1, rfl⟩, ⟨b, (hmem hb.1).mpr hb⟩,
        fun a ha => (hmem ho).mpr (h2 a ((hmem hb.1).mp ha))⟩
  · simp only [List.contains_iff_mem]
    constructor
    · rintro ⟨_, ⟨j, hj, ho, rfl⟩, -, h2⟩; exact ⟨j, hj, (hmem ho).mp h2⟩
    · rintro ⟨j, hj, h2⟩; exact ⟨_, ⟨j, hj, h2.1, rfl⟩, ⟨i, (hmem h2.1).mpr h2⟩, (hmem h2.1).mpr h2⟩

/-- The headers of constructs, as a set. -/
abbrev _root_.LeanSpv.Cfg.Facts.constructHeaders (F : Facts) : Nat := (F.headers ||| F.conts ||| F.cases) &&& F.reach

omit h1 in
theorem constructHeaders_rep : Rep (· ∈ g.labels) p (factsOf g p).constructHeaders (· ∈ (mkCtx g d).constructHeaders) :=
  ((((H.headers_rep hd).or (H.conts_rep hd)).or (H.cases_rep hd)).and (H.R_rep hd) H.inj).congr fun a _ => by
    rw [mem_constructHeaders, or_assoc, and_comm]

/-- The headers whose constructs contain `i`. -/
theorem outer_rep {i : Id} (hi : i ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (factsOf g p).outer (p i)) fun o => Rules.contains (mkCtx g d) o i = true := by
  have h2 : at0 (factsOf g p).outer (p i) = if (factsOf g p).constructHeaders.testBit (p i) = true then
      Facts.aroundHeader (g.blocks.length + 1) (factsOf g p).above (p i) else heads (g.blocks.length + 1) (at0 (factsOf g p).sig (p i)) :=
    H.table_at hi
  rw [h2]
  simp only [contains_iff, (H.constructHeaders_rep hd).at_ H.inj hi]
  split
  · intro o
    simp only [Facts.aroundHeader, testBit_orAll, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
    have key : ∀ k, (match (factsOf g p).above.get? (k * (g.blocks.length + 1) + p i) with
        | some r => heads (g.blocks.length + 1) r | none => 0).testBit o = true ↔
        ∃ a ∈ g.labels, p a = o ∧ (∃ b, InC g d (k, i) b) ∧ ∃ j < 4, ∀ b, InC g d (k, i) b → InC g d (j, a) b := by
      intro k
      have h3 := H.above_spec hd h1 (c := (k, i)) hi
      change match (factsOf g p).above.get? (k * (g.blocks.length + 1) + p i) with | none => _ | some r => _ at h3
      split at h3
      · rename_i h4; rw [h4]; simp [h3]
      · rename_i r h4
        rw [h4]
        rw [heads_rep H.lt' h3.2 o]
        simp only [h3.1, true_and]
    constructor
    · rintro ⟨k, hk, h3⟩
      obtain ⟨a, ha, h4, h5⟩ := (key k).mp h3
      exact ⟨a, ha, h4, k, by simp at hk; omega, h5⟩
    · rintro ⟨a, ha, h4, k, hk, h5⟩
      exact ⟨k, by simp; omega, (key k).mpr ⟨a, ha, h4, h5⟩⟩
  · exact heads_rep H.lt' (H.sig_rep hd h1 hi)

/-- The headers of the innermost constructs around `b`. -/
theorem inner_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (factsOf g p).inner (p b)) (· ∈ innermostHeaders (mkCtx g d) b) := by
  have h2 : at0 (factsOf g p).inner (p b) = innermost (at0 (factsOf g p).outer) (at0 (factsOf g p).outer (p b) &&& (factsOf g p).constructHeaders) :=
    H.table_at hb
  rw [h2]
  refine (innermost_rep H.inj ((H.outer_rep hd h1 hb).and (H.constructHeaders_rep hd) H.inj)
    (Q := fun o i => Rules.contains (mkCtx g d) o i = true) fun a ha _ => H.outer_rep hd h1 ha).congr fun a ha => ?_
  simp only [innermostHeaders, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact ⟨⟨h4, h3⟩, fun c hc => h5 c (mem_labels (mem_constructHeaders.mp hc.1).1) ⟨hc.2, hc.1⟩⟩
  · rintro ⟨⟨h4, h3⟩, h5⟩
    exact ⟨⟨h3, h4⟩, fun c _ hc => h5 c ⟨hc.2, hc.1⟩⟩

theorem family_sig {k : Nat} {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p (part (g.blocks.length + 1) k (at0 (factsOf g p).sig (p b))) fun h => InC g d (k, h) b :=
  Rep.part H.lt' (H.sig_rep hd h1 hb)

theorem loopSig_rep {b : Id} (hb : b ∈ g.labels) : Rep (· ∈ g.labels) p ((factsOf g p).loopSig (p b)) fun h => (mkCtx g d).loopC h b = true :=
  (H.family_sig hd h1 (k := 0) hb).congr fun _ _ => loopC_iff.symm
theorem selSig_rep {b : Id} (hb : b ∈ g.labels) : Rep (· ∈ g.labels) p ((factsOf g p).selSig (p b)) fun h => (mkCtx g d).selC h b = true :=
  (H.family_sig hd h1 (k := 1) hb).congr fun _ _ => selC_iff.symm
theorem contSig_rep {b : Id} (hb : b ∈ g.labels) : Rep (· ∈ g.labels) p ((factsOf g p).contSig (p b)) fun h => (mkCtx g d).contC h b = true :=
  (H.family_sig hd h1 (k := 2) hb).congr fun _ _ => contC_iff.symm
theorem caseSig_rep {b : Id} (hb : b ∈ g.labels) : Rep (· ∈ g.labels) p ((factsOf g p).caseSig (p b)) fun h => (mkCtx g d).caseC h b = true :=
  (H.family_sig hd h1 (k := 3) hb).congr fun _ _ => caseC_iff.symm

omit H hd h1 in
theorem mem_innermostOf {hs : List Id} {k : Id → Id → Bool} {b a : Id} : a ∈ innermostOf hs k b ↔
    (a ∈ hs ∧ k a b = true) ∧ ∀ c ∈ hs, k c b = true → c = a ∨ ¬ k a c = true := by
  simp only [innermostOf, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  exact and_congr_right fun _ => ⟨fun h c h1 h2 => h c ⟨h1, h2⟩, fun h c hc => h c hc.1 hc.2⟩

theorem innerLoop_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p ((factsOf g p).innerLoop (p b)) (· ∈ innermostLoop (mkCtx g d) b) :=
  (innermost_rep H.inj (H.loopSig_rep hd h1 hb) fun a ha _ => H.loopSig_rep hd h1 ha).congr fun a ha => by
    have hm : ∀ {c}, (mkCtx g d).loopC c b = true → c ∈ (mkCtx g d).loops := fun h => (loopC_iff.mp h).1
    rw [innermostLoop, mem_innermostOf]
    exact ⟨fun ⟨h2, h3⟩ => ⟨⟨hm h2, h2⟩, fun c hc h4 => h3 c (mem_labels (mem_loops.mp hc).1) h4⟩,
      fun ⟨h2, h3⟩ => ⟨h2.2, fun c _ h4 => h3 c (hm h4) h4⟩⟩

theorem innerCont_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p ((factsOf g p).innerCont (p b)) (· ∈ innermostContinue (mkCtx g d) b) :=
  (innermost_rep H.inj (H.contSig_rep hd h1 hb) fun a ha _ => H.contSig_rep hd h1 ha).congr fun a ha => by
    have hm : ∀ {c}, (mkCtx g d).contC c b = true → c ∈ (mkCtx g d).conts := fun h => List.mem_eraseDups.mpr (contC_iff.mp h).1
    rw [innermostContinue, mem_innermostOf]
    exact ⟨fun ⟨h2, h3⟩ => ⟨⟨hm h2, h2⟩, fun c hc h4 => h3 c (mem_labels (family_reach hd (contC_iff.mp h4)).1) h4⟩,
      fun ⟨h2, h3⟩ => ⟨h2.2, fun c _ h4 => h3 c (hm h4) h4⟩⟩

theorem innerSwitch_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p ((factsOf g p).innerSwitch (p b)) (· ∈ innermostSwitch (mkCtx g d) b) :=
  (innermost_rep H.inj ((H.selSig_rep hd h1 hb).and (H.switches_rep hd) H.inj) fun a ha _ => H.selSig_rep hd h1 ha).congr fun a ha => by
    rw [innermostSwitch, mem_innermostOf]
    exact ⟨fun ⟨h2, h3⟩ => ⟨⟨h2.2, h2.1⟩, fun c hc h4 => h3 c (mem_labels (mem_switches.mp hc).1) ⟨h4, hc⟩⟩,
      fun ⟨h2, h3⟩ => ⟨⟨h2.2, h2.1⟩, fun c _ h4 => h3 c h4.2 h4.1⟩⟩

omit H hd h1 in
theorem isEmpty_iff_rep {hs : List Id} {m : Nat} (hm : Rep (· ∈ g.labels) p m (· ∈ hs)) (hL : ∀ h ∈ hs, h ∈ g.labels) : none? m = hs.isEmpty := by
  rw [Bool.eq_iff_iff, none?, beq_iff_eq, hm.eq_zero, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  exact ⟨fun h a ha => h a (hL a ha) ha, fun h a _ => h a⟩

theorem inInner_eq {hs : List Id} {m : Nat} (hm : Rep (· ∈ g.labels) p m (· ∈ hs)) (hL : ∀ h ∈ hs, h ∈ g.labels) {b x : Id}
    (hb : b ∈ g.labels) (hx : x ∈ g.labels) : (factsOf g p).inInner m (p b) (p x) = inInnermost (mkCtx g d) hs b x := by
  show (!none? m && none? (diff (at0 (factsOf g p).sig (p b)) (at0 (factsOf g p).sig (p x)) &&& spread (g.blocks.length + 1) m)) = _
  rw [isEmpty_iff_rep hm hL, inInnermost]
  congr 1
  have hq := inPart_inj H.inj H.lt'
  rw [Bool.eq_iff_iff, none?, beq_iff_eq, (((H.sig_rep hd h1 hb).diff (H.sig_rep hd h1 hx) hq).and (spread_rep hm) hq).eq_zero]
  simp only [List.all_eq_true, mem_constructsAt, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  constructor
  · rintro h2 h hh _ ⟨k, hk, hf, rfl⟩
    by_cases h3 : InC g d (k, h) b
    · by_cases h4 : InC g d (k, h) x
      · right; simpa [InC, hf] using h4
      · exact absurd ⟨⟨h3, h4⟩, hk, hh⟩ (h2 (k, h) (hL h hh))
    · left; simpa [InC, hf] using h3
  · rintro h2 ⟨k, h⟩ _ ⟨⟨h3, h4⟩, hk, hh⟩
    rcases h2 h hh _ ⟨k, hk, h3.1, rfl⟩ with h5 | h5
    · exact h5 (by simpa [InC, h3.1] using h3)
    · exact h4 (by simpa [InC, h3.1] using h5)

omit H hd h1 in
theorem innermostHeaders_mem {b h : Id} (hh : h ∈ innermostHeaders (mkCtx g d) b) : h ∈ g.labels := by
  simp only [innermostHeaders, List.mem_filter] at hh
  exact mem_labels (mem_constructHeaders.mp hh.1.1).1

theorem exitEdge_eq {b x : Id} (hb : b ∈ g.labels) (hx : x ∈ g.succs b) :
    (factsOf g p).exitEdge (p b) (p x) = Rules.exitEdge g (mkCtx g d) b x := by
  have hxL := H.succ_mem hb hx
  have h2 := H.inner_rep hd h1 hb
  simp only [Facts.exitEdge, Rules.exitEdge, isEdge, List.contains_iff_mem.mpr hx, Bool.true_and,
    isEmpty_iff_rep h2 fun _ => innermostHeaders_mem, H.inInner_eq hd h1 h2 (fun _ => innermostHeaders_mem) hb hxL]

end Numbered

#leanspv_verify_axioms Numbered.sig_rep
#leanspv_verify_axioms Numbered.exitEdge_eq

end LeanSpv.Cfg
