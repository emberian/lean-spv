import LeanSpv.Cfg.FastRules

/-!
# The checker decides structural validity (`LeanSpv.Cfg.FastSound`)

`checkStructuredCfgFast_iff`: `checkStructuredCfgFast g = true ↔ StructurallyValid g`, for every graph.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Core.Bits Rules

attribute [-instance] UInt32.instDecidableForall UInt32.instDecidableExists

variable {ι : Type} {g : Fn ι} {p : Id → Nat} {d : DomRel}

/-- The path definitions always have Boolean functions that agree with them. -/
theorem DomRel.exists_correct (g : Fn ι) : ∃ d : DomRel, d.Correct g := by
  classical
  exact ⟨⟨fun b => decide (Reach g b), fun a b => decide (SDom g a b), fun b a => decide (SPDom g b a)⟩, by simp, by simp, by simp⟩

/-! ## Numbering -/

theorem get?_ofList {β : Type} (l : List (Id × β)) (k : Id) :
    (∀ v, (IdMap.ofList l).get? k = some v → (k, v) ∈ l) ∧ (k ∈ l.map (·.1) → ((IdMap.ofList l).get? k).isSome = true) := by
  suffices ∀ (l : List (Id × β)) (m : IdMap β), (∀ v, (IdMap.insertMany m l).get? k = some v → (k, v) ∈ l ∨ m.get? k = some v) ∧
      ((k ∈ l.map (·.1) ∨ (m.get? k).isSome = true) → ((IdMap.insertMany m l).get? k).isSome = true) by
    obtain ⟨h1, h2⟩ := this l {}
    exact ⟨fun v h => (h1 v h).resolve_right (by simp), fun h => h2 (.inl h)⟩
  intro l
  induction l with
  | nil => intro m; exact ⟨fun v h => .inr h, fun h => h.resolve_left (by simp)⟩
  | cons x l ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (m.insert x.1 x.2)
    refine ⟨fun v h => ?_, fun h => h2 ?_⟩
    · rcases h1 v h with h | h
      · exact .inl (by simp [h])
      · rw [IdMap.get?_insert] at h
        split at h
        · rename_i hk; cases h; exact .inl (by simp [hk])
        · exact .inr h
    · rw [IdMap.get?_insert]
      by_cases hk : k = x.1
      · right; simp [hk]
      · rw [ite_eq_right hk]
        rcases h with h | h
        · exact .inl (by simpa [hk] using h)
        · exact .inr h

theorem posOf_spec (g : Fn ι) (a : Id) :
    (a ∈ g.labels → g.labels[posOf g (positions g) a]? = some a) ∧ (posOf g (positions g) a < g.blocks.length → a ∈ g.labels) := by
  obtain ⟨h1, h2⟩ := get?_ofList g.labels.zipIdx a
  unfold posOf positions
  constructor
  · intro ha
    have h3 := h2 (by simpa using ha)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h3
    rw [hi]
    exact List.mem_zipIdx_iff_getElem?.mp (h1 i hi)
  · intro h
    split at h
    · rename_i i hi
      exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (h1 i hi))
    · omega

theorem numbered_iff {l : List Id} {i : Nat} : numbered p l i = true ↔ ∀ j a, l[j]? = some a → p a = i + j := by
  induction l generalizing i with
  | nil => simp [numbered]
  | cons a l ih =>
    rw [numbered, Bool.and_eq_true, ih, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩ j b hj
      cases j with
      | zero => simp at hj; subst hj; simpa using h1
      | succ j => rw [h2 j b (by simpa using hj)]; omega
    · intro h
      exact ⟨h 0 a (by simp), fun j b hj => by rw [h (j + 1) b (by simpa using hj)]; omega⟩

/-- `closed` is the part of well-formedness that the numbering needs. -/
theorem closed_iff (g : Fn ι) : closed g (posOf g (positions g)) = true ↔
    g.blocks ≠ [] ∧ g.labels.Nodup ∧ ∀ a ∈ g.labels, ∀ b ∈ g.structSucc a, b ∈ g.labels := by
  have hlen : g.labels.length = g.blocks.length := by simp [Fn.labels]
  have hlt : ∀ x, posOf g (positions g) x < g.blocks.length ↔ x ∈ g.labels := fun x => by
    refine ⟨(posOf_spec g x).2, fun h => ?_⟩
    have := (posOf_spec g x).1 h
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp this).1
  have hnd : numbered (posOf g (positions g)) g.labels 0 = true ↔ g.labels.Nodup := by
    rw [numbered_iff, List.Nodup, List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hij he
      have h2 := h j _ (List.getElem?_eq_getElem hj)
      have h3 := h i _ (List.getElem?_eq_getElem hi)
      rw [he] at h3
      omega
    · intro h j a hj
      have h1 := (posOf_spec g a).1 (List.mem_of_getElem? hj)
      obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨h3, h3'⟩ := List.getElem?_eq_some_iff.mp h1
      rw [Nat.zero_add]
      rcases Nat.lt_trichotomy (posOf g (positions g) a) j with h4 | h4 | h4
      · exact absurd (h3'.trans h2'.symm) (h _ _ h3 h2 h4)
      · exact h4
      · exact absurd (h2'.trans h3'.symm) (h _ _ h2 h3 h4)
  have hopt : ∀ o : Option Id, o.all (fun x => decide (x ∈ g.labels)) = true ↔ ∀ b, o = some b → b ∈ g.labels := by
    intro o; cases o <;> simp
  rw [closed, Bool.and_eq_true, Bool.and_eq_true, hnd, Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hn => ?_
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, hlt, hopt]
  constructor
  · intro h a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hblk := block?_label hn hx
    rw [mem_structSucc, succs_eq hblk, mergeOf_eq hblk, contOf_eq hblk] at hb
    rcases hb with hb | hb | hb
    · exact (h x hx).1.1 b hb
    · exact (h x hx).1.2 b hb
    · exact (h x hx).2 b hb
  · intro h x hx
    have hblk := block?_label hn hx
    have h2 := h x.label (List.mem_map_of_mem hx)
    simp only [mem_structSucc, succs_eq hblk, mergeOf_eq hblk, contOf_eq hblk] at h2
    exact ⟨⟨fun b hb => h2 b (.inl hb), fun b hb => h2 b (.inr (.inl hb))⟩, fun b hb => h2 b (.inr (.inr hb))⟩

theorem numbered_of (h : g.blocks ≠ [] ∧ g.labels.Nodup ∧ ∀ a ∈ g.labels, ∀ b ∈ g.structSucc a, b ∈ g.labels) :
    Numbered g (posOf g (positions g)) := by
  have hlen : g.labels.length = g.blocks.length := by simp [Fn.labels]
  refine ⟨h.1, h.2.1, h.2.2, fun a b ha hb he => ?_, fun a ha => ?_, fun i hi => ?_⟩
  · have h1 := (posOf_spec g a).1 ha
    rw [he, (posOf_spec g b).1 hb] at h1
    exact (Option.some.inj h1).symm
  · rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ((posOf_spec g a).1 ha)).1
  · have hi' : i < g.labels.length := by omega
    have h1 : g.labels[i]? = some g.labels[i] := List.getElem?_eq_getElem hi'
    have hm := List.mem_of_getElem? h1
    have h2 := (numbered_iff.mp (by have := (closed_iff g).mpr h; simp only [closed, Bool.and_eq_true] at this; exact this.1.2)) i _ h1
    exact ⟨_, hm, by omega⟩

/-! ## Well-formedness -/

theorem setOf_iff {n : Nat} : ∀ {l : List Nat} {s r : Nat}, setOf n l s = some r ↔
    l.Nodup ∧ (∀ i ∈ l, i < n ∧ s.testBit i = false) ∧ ∀ i, r.testBit i = (s.testBit i || decide (i ∈ l))
  | [], s, r => by
    simp only [setOf, Option.some.injEq, List.nodup_nil, List.not_mem_nil, false_implies, implies_true, decide_false, Bool.or_false, true_and]
    exact ⟨fun h _ => by rw [h], fun h => Nat.eq_of_testBit_eq fun i => (h i).symm⟩
  | j :: l, s, r => by
    have hcons : ∀ i, decide (i ∈ j :: l) = (decide (j = i) || decide (i ∈ l)) := fun i => by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, List.mem_cons]
      exact or_congr eq_comm Iff.rfl
    rw [setOf]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      rw [force_eq, setOf_iff, List.nodup_cons]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hj : j ∉ l := fun hj => by have := (h2 j hj).2; simp at this
        refine ⟨⟨hj, h1⟩, fun i hi => ?_, fun i => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact h
          · have := h2 i hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact ⟨this.1, this.2.1⟩
        · rw [h3 i, Nat.testBit_or, testBit_bit, hcons, Bool.or_assoc]
      · rintro ⟨⟨hj, h1⟩, h2, h3⟩
        refine ⟨h1, fun i hi => ?_, fun i => ?_⟩
        · have := h2 i (by simp [hi])
          refine ⟨this.1, ?_⟩
          rw [Nat.testBit_or, this.2, testBit_bit, Bool.false_or, decide_eq_false_iff_not]
          rintro rfl; exact hj hi
        · rw [h3 i, Nat.testBit_or, testBit_bit, hcons, Bool.or_assoc]
    · rename_i h
      constructor
      · intro h2; cases h2
      · rintro ⟨-, h2, -⟩
        exact absurd (by simp [h2 j (by simp)]) h

theorem Numbered.wellFormed_iff (H : Numbered g p) (hp : ∀ x, p x < g.blocks.length → x ∈ g.labels) :
    wellFormed g p (factsOf g p) = true ↔ WellFormed g := by
  have hphi : ∀ b ∈ g.blocks, ∀ q ∈ b.phis, (setOf g.blocks.length (q.incoming.map fun x => p x.2) 0 == some (at0 (factsOf g p).preds (p b.label))) = true ↔
      (q.incoming.map (·.2)).Nodup ∧ (∀ a ∈ g.preds b.label, a ∈ q.incoming.map (·.2)) ∧ (∀ a ∈ q.incoming.map (·.2), a ∈ g.preds b.label) := by
    intro b hb q hq
    have hbL : b.label ∈ g.labels := List.mem_map_of_mem hb
    have hpr : ∀ a, a ∈ g.preds b.label ↔ a ∈ g.labels ∧ b.label ∈ g.succs a := by
      intro a; simp [Fn.preds]
    have hm : (q.incoming.map fun x => p x.2) = (q.incoming.map (·.2)).map p := by rw [List.map_map]; rfl
    rw [beq_iff_eq, hm, setOf_iff]
    generalize q.incoming.map (·.2) = l
    have hrep := H.preds_rep hbL
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hlL : ∀ a ∈ l, a ∈ g.labels := fun a ha => hp a (h2 (p a) (List.mem_map_of_mem ha)).1
      have hmem : ∀ a ∈ g.labels, b.label ∈ g.succs a ↔ a ∈ l := by
        intro a ha
        rw [← hrep.at_ H.inj ha, h3]
        simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq, List.mem_map]
        exact ⟨fun ⟨c, hc, he⟩ => H.inj c a (hlL c hc) ha he ▸ hc, fun h => ⟨a, h, rfl⟩⟩
      refine ⟨List.Pairwise.of_map p (fun a b h h' => h (h' ▸ rfl)) h1, fun a ha => ?_, fun a ha => ?_⟩
      · rw [hpr] at ha; exact (hmem a ha.1).mp ha.2
      · rw [hpr]; exact ⟨hlL a ha, (hmem a (hlL a ha)).mpr ha⟩
    · rintro ⟨h1, h2, h3⟩
      have hlL : ∀ a ∈ l, a ∈ g.labels := fun a ha => ((hpr a).mp (h3 a ha)).1
      refine ⟨?_, fun i hi => ?_, fun i => ?_⟩
      · rw [List.Nodup, List.pairwise_map]
        exact List.Pairwise.imp_of_mem (fun ha hb h he => h (H.inj _ _ (hlL _ ha) (hlL _ hb) he)) h1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact ⟨H.lt a (hlL a ha), by simp⟩
      · rw [Bool.eq_iff_iff, hrep i]
        simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq, List.mem_map]
        exact ⟨fun ⟨a, ha, he, h⟩ => ⟨a, h2 a ((hpr a).mpr ⟨ha, h⟩), he⟩, fun ⟨a, ha, he⟩ => ⟨a, hlL a ha, he, ((hpr a).mp (h3 a ha)).2⟩⟩
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨H.nonempty, H.nodup, H.edges, fun b hb q hq => (hphi b hb q hq).mp (h1 b hb q hq), fun b hb m c h => ?_, fun b hb x t f h => ?_⟩
    · have := h2 b hb; simpa [h] using this
    · have := h3 b hb; simpa [h] using this
  · rintro ⟨-, -, -, h1, h2, h3⟩
    refine ⟨⟨fun b hb q hq => (hphi b hb q hq).mpr (h1 b hb q hq), fun b hb => ?_⟩, fun b hb => ?_⟩
    · split
      · rename_i m c h; simpa using h2 b hb m c h
      · rfl
    · split
      · rename_i x t f h; simpa using h3 b hb x t f h
      · rfl

/-! ## Acyclicity -/

theorem Numbered.forward_eq (H : Numbered g p) (hd : d.Correct g) {a : Id} (ha : a ∈ g.labels) :
    (factsOf g p).forward (nodeOf g p a) = (fwdSucc g d a).map p := by
  rw [Facts.forward, structSucc_nodeOf, fwdSucc, List.filter_map]
  congr 1
  refine List.filter_congr fun b hb => ?_
  have hbL := H.edges a ha b hb
  show (!(((g.succs a).map p).contains (p b) && (factsOf g p).sdom (p b) (p a))) = _
  rw [H.sdom_eq hd hbL ha, backEdge, isEdge]
  congr 2
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨c, hc, he⟩ => H.inj c b (H.succ_mem ha hc) hbL he ▸ hc, fun h => ⟨b, h, rfl⟩⟩

theorem Numbered.acyclic_iff (H : Numbered g p) (hd : d.Correct g) : (factsOf g p).acyclic = true ↔ StructurallyAcyclic g d := by
  let es := Facts.awayEqns (g.blocks.length + 1) (g.labels.map (nodeOf g p)) (factsOf g p).forward
  have hfL : ∀ a ∈ g.labels, ∀ b ∈ fwdSucc g d a, b ∈ g.labels := fun a ha b hb => H.edges a ha b (List.mem_filter.mp hb).1
  have hkeys : ∀ q ∈ es, ∃ x ∈ g.labels, q = ⟨p x, (fwdSucc g d x).map p, diff (below (g.blocks.length + 1)) (bit (p x)), 0⟩ := by
    intro q hq
    simp only [es, Facts.awayEqns, List.mem_map, List.mem_reverse] at hq
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
    exact ⟨x, hx, by rw [H.forward_eq hd hx]; rfl⟩
  have hmem : ∀ x ∈ g.labels, ∃ q ∈ es, q.key = p x := by
    intro x hx
    simp only [es, Facts.awayEqns, List.mem_map, List.mem_reverse]
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have key : ∀ a ∈ g.labels, ∀ b ∈ g.labels, (at0 (Solve.solve g.blocks.length (g.blocks.length + 1) es) (p b)).testBit (p a) = true ↔
      ¬ PathIn (fwdSucc g d) anyNode b a := by
    intro a ha b hb
    obtain ⟨q, hq, hqk⟩ := hmem b hb
    have hs := Solve.solve_spec (n := g.blocks.length) (w := g.blocks.length + 1) (i := p a)
      (fun q hq => by obtain ⟨x, hx, rfl⟩ := hkeys q hq; exact H.lt x hx)
      (fun q hq y hy => by
        obtain ⟨x, hx, rfl⟩ := hkeys q hq
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact hmem z (hfL x hx z hz)) hq (H.lt' a ha)
    rw [hqk] at hs
    refine hs.trans (not_congr ?_)
    rw [leaves_backward (L := (· ∈ g.labels)) (next := fwdSucc g d) (drop := fun x => decide (x = a)) (pass := anyNode) H.inj hfL
      (fun _ _ _ => rfl) (fun q hq => ?_) hmem hb]
    · constructor
      · rintro ⟨x, _, hx, hpath⟩
        rw [decide_eq_true_eq] at hx
        exact hx ▸ hpath
      · exact fun h => ⟨a, ha, by simp, h⟩
    · obtain ⟨x, hx, rfl⟩ := hkeys q hq
      refine ⟨x, hx, rfl, ?_, by simp [anyNode], rfl⟩
      rw [testBit_diff, testBit_below, testBit_bit, decide_eq_true (H.lt' a ha), Bool.true_and]
      congr 1
      rw [decide_eq_decide]
      exact H.eq_iff hx ha
  show (factsOf g p).forIn (factsOf g p).reach (fun x => ((factsOf g p).forward x).all fun b =>
    (at0 (Solve.solve g.blocks.length (g.blocks.length + 1) es) b).testBit x.pos) = true ↔ _
  rw [H.forR hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have haL := mem_labels ha
  rw [H.forward_eq hd haL, List.all_map, List.all_eq_true]
  exact forall_congr' fun b => forall_congr' fun hb => key a haL b (hfL a haL b hb)

/-! ## The theorem -/

/-- **`checkStructuredCfgFast` decides `StructurallyValid`.** -/
theorem checkStructuredCfgFast_iff (g : Fn ι) : checkStructuredCfgFast g = true ↔ StructurallyValid g := by
  unfold checkStructuredCfgFast
  dsimp only
  rw [Bool.and_eq_true, closed_iff]
  constructor
  · rintro ⟨hc, h⟩
    have H := numbered_of hc
    rw [make_eq hc.2.1, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨d, hd⟩ := DomRel.exists_correct g
    exact ⟨(H.wellFormed_iff fun x => (posOf_spec g x).2).mp h.1.1, d, hd, (H.verdicts_iff hd).mp h.1.2, (H.acyclic_iff hd).mp h.2⟩
  · rintro ⟨hw, d, hd, hr, ha⟩
    have hc := And.intro hw.nonempty (And.intro hw.nodup hw.targets)
    have H := numbered_of hc
    refine ⟨hc, ?_⟩
    rw [make_eq hc.2.1, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨(H.wellFormed_iff fun x => (posOf_spec g x).2).mpr hw, (H.verdicts_iff hd).mpr hr⟩, (H.acyclic_iff hd).mpr ha⟩

/-- An accepted function is structurally valid. -/
theorem checkStructuredCfgFast_sound (g : Fn ι) (h : checkStructuredCfgFast g = true) : StructurallyValid g :=
  (checkStructuredCfgFast_iff g).mp h

instance (g : Fn ι) : Decidable (StructurallyValid g) := decidable_of_iff _ (checkStructuredCfgFast_iff g)

/-- `violations` names a rule exactly when the graph is not valid. -/
theorem violations_eq_nil_iff (g : Fn ι) : violations g = [] ↔ StructurallyValid g := by
  rw [← checkStructuredCfgFast_iff]
  unfold violations checkStructuredCfgFast
  dsimp only
  have key : ∀ l : List (String × Bool), (l.filter (!·.2)).map (·.1) = [] ↔ l.all (·.2) = true := by
    intro l; simp [List.filter_eq_nil_iff]
  cases closed g (posOf g (positions g)) with
  | false => simp
  | true =>
    simp only [ite_true, List.append_eq_nil_iff, key, Bool.true_and, Bool.and_eq_true]
    refine and_congr (and_congr ?_ Iff.rfl) ?_ <;> split <;> simp_all

#leanspv_verify_axioms checkStructuredCfgFast_iff
#leanspv_verify_axioms violations_eq_nil_iff

end LeanSpv.Cfg
