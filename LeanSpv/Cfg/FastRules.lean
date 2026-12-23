import LeanSpv.Cfg.FastSig

/-!
# The rules of the fast checker are the rules of the model (`LeanSpv.Cfg.FastRules`)

`Facts.verdicts` holds exactly when `Rules.All` does, rule by rule.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Core.Bits Rules

attribute [-instance] UInt32.instDecidableForall UInt32.instDecidableExists

variable {ι : Type} {g : Fn ι} {p : Id → Nat} {d : DomRel}

theorem all_map? {o : Option Id} {f : Nat → Bool} : (o.map p).all f = true ↔ ∀ m, o = some m → f (p m) = true := by
  cases o <;> simp

theorem mem_toList {o : Option Id} {P : Id → Prop} : (∀ m ∈ o.toList, P m) ↔ ∀ m, o = some m → P m := by cases o <;> simp

/-- A loop header has a merge block. -/
theorem merge_of_cont {x c : Id} (h : g.contOf x = some c) : ∃ m, g.mergeOf x = some m := by
  cases hb : g.block? x with
  | none => simp [Fn.contOf, hb] at h
  | some y =>
    rw [contOf_eq hb] at h
    rw [mergeOf_eq hb]
    revert h
    cases y.merge <;> simp [MergeAnn.cont?, MergeAnn.merge?]

theorem forIn_iff {s : Nat} {P : Id → Prop} {f : Node → Bool} (hi : Rep.Inj (· ∈ g.labels) p) (hs : Rep (· ∈ g.labels) p s P) :
    (factsOf g p).forIn s f = true ↔ ∀ a ∈ g.labels, P a → f (nodeOf g p a) = true := by
  show ((g.labels.map (nodeOf g p)).all fun x => !s.testBit x.pos || f x) = true ↔ _
  simp only [List.all_map, List.all_eq_true, Function.comp, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  show ¬ s.testBit (p a) = true ∨ _ ↔ _
  rw [hs.at_ hi ha]
  exact ⟨fun h hP => h.resolve_left fun hn => hn hP, fun h => (Classical.em (P a)).elim (fun hP => .inr (h hP)) .inl⟩

theorem none?_iff {s : Nat} {P : Id → Prop} (hs : Rep (· ∈ g.labels) p s P) : none? s = true ↔ ∀ a ∈ g.labels, ¬ P a := by
  rw [none?, beq_iff_eq, hs.eq_zero]

theorem not_none?_iff {s : Nat} {P : Id → Prop} (hs : Rep (· ∈ g.labels) p s P) : (!none? s) = true ↔ ∃ a ∈ g.labels, P a := by
  rw [none?, Bool.not_eq_true', beq_eq_false_iff_ne, hs.ne_zero]

namespace Numbered

variable (H : Numbered g p) (hd : d.Correct g)
include H hd

theorem forR {f : Node → Bool} : (factsOf g p).forIn (factsOf g p).reach f = true ↔ ∀ a ∈ R g d, f (nodeOf g p a) = true := by
  rw [forIn_iff H.inj (H.R_rep hd)]
  exact ⟨fun h a ha => h a (mem_labels ha) ha, fun h a _ ha => h a ha⟩

theorem forLoops {f : Node → Bool} : (factsOf g p).forIn (factsOf g p).loops f = true ↔ ∀ a ∈ loops g d, f (nodeOf g p a) = true := by
  rw [forIn_iff H.inj (H.loops_rep hd)]
  exact ⟨fun h a ha => h a (mem_labels (mem_loops.mp ha).1) ha, fun h a _ ha => h a ha⟩

theorem forHeaders {f : Node → Bool} : (factsOf g p).forIn (factsOf g p).headers f = true ↔ ∀ a ∈ headers g d, f (nodeOf g p a) = true := by
  rw [forIn_iff H.inj (H.headers_rep hd)]
  exact ⟨fun h a ha => h a (mem_labels (mem_headers.mp ha).1) ha, fun h a _ ha => h a ha⟩

theorem forSwitches {f : Node → Bool} : (factsOf g p).forIn (factsOf g p).switches f = true ↔ ∀ a ∈ switches g d, f (nodeOf g p a) = true := by
  rw [forIn_iff H.inj (H.switches_rep hd)]
  exact ⟨fun h a ha => h a (mem_labels (mem_switches.mp ha).1) ha, fun h a _ ha => h a ha⟩

omit H hd in
theorem L_of_loops {h : Id} (hh : h ∈ loops g d) : h ∈ g.labels := mem_labels (mem_loops.mp hh).1
omit H hd in
theorem L_of_headers {h : Id} (hh : h ∈ headers g d) : h ∈ g.labels := mem_labels (mem_headers.mp hh).1
omit H hd in
theorem L_of_switches {h : Id} (hh : h ∈ switches g d) : h ∈ g.labels := mem_labels (mem_switches.mp hh).1

omit H hd in
theorem isEdge_iff {a b : Id} : isEdge g a b = true ↔ b ∈ g.succs a := by rw [isEdge, List.contains_iff_mem]

theorem uniqueMerge_iff : (factsOf g p).uniqueMerge = true ↔ UniqueMergeBlock g (mkCtx g d) := by
  have key : ∀ m ∈ g.labels, (match elems (at0 (factsOf g p).mergeInv (p m) &&& (factsOf g p).headers) with | [] | [_] => true | _ => false) = true ↔
      ∀ a ∈ headers g d, ∀ b ∈ headers g d, g.mergeOf a = some m → g.mergeOf b = some m → a = b := by
    intro m hm
    have hr := (H.mergeInv_rep hm).and (H.headers_rep hd) H.inj
    have hmem : ∀ i, i ∈ elems (at0 (factsOf g p).mergeInv (p m) &&& (factsOf g p).headers) ↔ _ := fun i => mem_elems.trans (hr i)
    have hnd := nodup_elems (at0 (factsOf g p).mergeInv (p m) &&& (factsOf g p).headers)
    revert hmem hnd
    generalize elems (at0 (factsOf g p).mergeInv (p m) &&& (factsOf g p).headers) = l
    intro hmem hnd
    have hin : ∀ a ∈ headers g d, g.mergeOf a = some m → p a ∈ l := fun a ha h => (hmem _).mpr ⟨a, L_of_headers ha, rfl, h, ha⟩
    match l, hmem, hnd, hin with
    | [], _, _, hin => simp only [true_iff]; intro a ha _ _ h; exact absurd (hin a ha h) (by simp)
    | [i], _, _, hin =>
      simp only [true_iff]
      intro a ha b hb h h'
      have h1 := hin a ha h
      have h2 := hin b hb h'
      rw [List.mem_singleton] at h1 h2
      exact H.inj a b (L_of_headers ha) (L_of_headers hb) (h1.trans h2.symm)
    | i :: j :: l, hmem, hnd, _ =>
      simp only [Bool.false_eq_true, false_iff]
      intro h
      obtain ⟨a, _, h1, h2, h3⟩ := (hmem i).mp (by simp)
      obtain ⟨b, _, h4, h5, h6⟩ := (hmem j).mp (by simp)
      have := h a h3 b h6 h2 h5
      subst this
      simp [← h1, ← h4] at hnd
  show ((g.labels.map (nodeOf g p)).all _) = true ↔ _
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h a ha b hb hne he
    obtain ⟨-, m, hm⟩ := mem_headers.mp ha
    exact hne ((key m (H.merge_mem (L_of_headers ha) hm)).mp (h m (H.merge_mem (L_of_headers ha) hm)) a ha b hb hm (he ▸ hm))
  · intro h m hm
    exact (key m hm).mpr fun a ha b hb h1 h2 => Classical.byContradiction fun hne => h a ha b hb hne (h1.trans h2.symm)

theorem headerDomMerge_iff : (factsOf g p).headerDomMerge = true ↔ HeaderBlockStrictlyStructurallyDominatesItsMergeBlock g d (mkCtx g d) := by
  rw [Facts.headerDomMerge, H.forHeaders hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [mem_toList]
  simp only [nodeOf, all_map?, Bool.and_eq_true, bne_iff_ne]
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  rw [Ne, H.eq_iff (L_of_headers ha) (H.merge_mem (L_of_headers ha) hm), H.sdom_eq hd (L_of_headers ha) (H.merge_mem (L_of_headers ha) hm)]

theorem backEdgesToLoop_iff : (factsOf g p).backEdgesToLoop = true ↔ BackEdgesBranchToLoopHeader g d (mkCtx g d) := by
  rw [Facts.backEdgesToLoop, H.forR hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  simp only [nodeOf, List.all_map, List.all_eq_true, Function.comp]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  have hbL := H.succ_mem (mem_labels ha) hb
  rw [H.sdom_eq hd hbL (mem_labels ha), Bool.or_eq_true, (H.loops_rep hd).at_ H.inj hbL, backEdge, isEdge, List.contains_iff_mem.mpr hb, Bool.true_and, loops, List.mem_filter]
  cases hs : d.sdom b a with
  | false => simp
  | true => simp [mem_R, hbL, (hd.reach_of_sdom hs).1]

theorem loopDomCont_iff : (factsOf g p).loopDomCont = true ↔ LoopHeaderStructurallyDominatesContinueTarget g d (mkCtx g d) := by
  rw [Facts.loopDomCont, H.forLoops hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [mem_toList]
  simp only [nodeOf, all_map?]
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  rw [H.sdom_eq hd (L_of_loops ha) (H.cont_mem (L_of_loops ha) hm)]

theorem switchDomCases_iff : (factsOf g p).switchDomCases = true ↔ OpSwitchBlockDominatesAllItsCases g d (mkCtx g d) := by
  rw [Facts.switchDomCases, H.forSwitches hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [H.cases_nodeOf (L_of_switches ha), List.all_map, List.all_eq_true]
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  show (factsOf g p).sdom (p a) (p m) = true ↔ _
  rw [H.sdom_eq hd (L_of_switches ha) (H.succ_mem (L_of_switches ha) (mem_cases.mp hm).1)]

omit hd in
theorem entryNotTargeted_iff : (factsOf g p).entryNotTargeted (p g.entry) = true ↔ EntryBlockIsNotTargeted g := by
  rw [Facts.entryNotTargeted, none?_iff (H.preds_rep H.entry_mem)]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [← Bool.not_eq_true, isEdge_iff]

theorem loopMergeLast_iff : (factsOf g p).loopMergeLast = true ↔ OpLoopMergeSecondToLast g (mkCtx g d) := by
  rw [Facts.loopMergeLast, H.forLoops hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  simp [nodeOf]

theorem selMergeLast_iff : (factsOf g p).selMergeLast = true ↔ OpSelectionMergeSecondToLast g (mkCtx g d) := by
  rw [Facts.selMergeLast, forIn_iff H.inj (H.sels_rep hd)]
  constructor
  · intro h a ha hs hw
    have := h a (L_of_headers ha) ⟨ha, hs⟩
    simpa [nodeOf, hw] using this
  · intro h a _ ⟨ha, hs⟩
    simp only [nodeOf, List.length_map, Bool.or_eq_true, beq_iff_eq]
    cases hw : isSwitch g a with
    | true => exact .inl rfl
    | false => exact .inr (h a ha hs hw)

theorem switchIsSel_iff : (factsOf g p).switchIsSel = true ↔ SwitchIsSelectionHeader g (mkCtx g d) := by
  rw [Facts.switchIsSel, none?_iff ((H.switches_rep hd).diff (H.sels_rep hd) H.inj)]
  constructor
  · intro h a ha
    exact (Classical.not_not.mp fun hn => h a (L_of_switches ha) ⟨ha, hn⟩).2
  · rintro h a _ ⟨ha, hn⟩
    have := h a ha
    refine hn ⟨List.mem_filter.mpr ⟨(mem_switches.mp ha).1, ?_⟩, this⟩
    simp only [isSel, Bool.and_eq_true] at this
    exact this.1

theorem avoidCondLoop_iff : (factsOf g p).avoidCondLoop = true ↔ AvoidConditionalBranchOnLoopHeader g (mkCtx g d) := by
  rw [Facts.avoidCondLoop, H.forLoops hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have haL := L_of_loops ha
  have key : ∀ (o : Option Id), (∀ m, o = some m → m ∈ g.labels) → ∀ b ∈ g.labels, (o.map p == some (p b)) = (o == some b) := by
    intro o ho b hb
    cases o with
    | none => rfl
    | some m =>
      rw [Bool.eq_iff_iff]
      simp [H.eq_iff (ho m rfl) hb]
  simp only [nodeOf, List.length_map, List.any_map, Bool.or_eq_true, bne_iff_ne, List.any_eq_true, Function.comp, isMergeOf, isContOf]
  constructor
  · intro h hl
    obtain ⟨b, hb, h2⟩ := h.resolve_left fun hn => hn hl
    rw [key _ (fun _ h => H.merge_mem haL h) b (H.succ_mem haL hb), key _ (fun _ h => H.cont_mem haL h) b (H.succ_mem haL hb)] at h2
    exact ⟨b, hb, h2⟩
  · intro h
    by_cases hl : (g.succs a).length = 2
    · obtain ⟨b, hb, h2⟩ := h hl
      refine .inr ⟨b, hb, ?_⟩
      rw [key _ (fun _ h => H.merge_mem haL h) b (H.succ_mem haL hb), key _ (fun _ h => H.cont_mem haL h) b (H.succ_mem haL hb)]
      exact h2
    · exact .inl hl

/-! ## One back edge -/

theorem oneBackEdge_iff : (factsOf g p).oneBackEdge = true ↔ OneBackEdgeBranchingToLoopHeader g d (mkCtx g d) := by
  rw [Facts.oneBackEdge, (H.loops_rep hd).all]
  have key : ∀ h ∈ loops g d, (match (factsOf g p).backs (p h) with
      | [e] => (((factsOf g p).succ.get? e).getD []).count (p h) == 1 | _ => false) = true ↔
      ((R g d).flatMap fun a => if backEdge g d a h then (g.succs a).filter (· == h) else []).length = 1 := by
    intro h hh
    have hhL := L_of_loops hh
    have hR : (R g d).Nodup := H.nodup.filter _
    have hmem := fun a (ha : a ∈ g.labels) => H.mem_backs hd hhL (i := p a)
    have hm : ∀ a ∈ g.labels, p a ∈ (factsOf g p).backs (p h) ↔ a ∈ R g d ∧ backEdge g d a h = true := by
      intro a ha
      rw [hmem a ha]
      exact ⟨fun ⟨b, hb, h2, h3⟩ => H.inj b a hb ha h2 ▸ h3, fun h3 => ⟨a, ha, rfl, h3⟩⟩
    have hback : ∀ i ∈ (factsOf g p).backs (p h), ∃ a ∈ R g d, p a = i ∧ backEdge g d a h = true := by
      intro i hi
      obtain ⟨a, _, h2, h3, h4⟩ := (H.mem_backs hd hhL).mp hi
      exact ⟨a, h3, h2, h4⟩
    have hbn : ((factsOf g p).backs (p h)).Nodup := (nodup_elems _).filter _
    have hcount : ∀ a ∈ R g d, (((factsOf g p).succ.get? (p a)).getD []).count (p h) = ((g.succs a).filter (· == h)).length := by
      intro a ha
      rw [H.succ_at (mem_labels ha), Option.getD_some, ← List.count_eq_length_filter]
      have : ∀ l : List Id, (∀ b ∈ l, b ∈ g.labels) → (l.map p).count (p h) = l.count h := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b l ih =>
          intro hl
          rw [List.map_cons, List.count_cons, List.count_cons, ih fun b hb => hl b (by simp [hb])]
          congr 1
          have := H.eq_iff (hl b (by simp)) hhL
          by_cases hbh : b = h
          · simp [hbh]
          · have : p b ≠ p h := fun he => hbh (this.mp he)
            simp [hbh, this]
      exact this _ fun b hb => H.succ_mem (mem_labels ha) hb
    have hpos : ∀ a ∈ R g d, backEdge g d a h = true → 1 ≤ ((g.succs a).filter (· == h)).length := by
      intro a ha hb
      simp only [backEdge, Bool.and_eq_true, isEdge, List.contains_iff_mem] at hb
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hb.1, by simp⟩)
    -- the list of the rule, one block at a time
    have hlen : ∀ l : List Id, l.Nodup → (∀ a ∈ l, a ∈ R g d) →
        ((∀ a ∈ l, backEdge g d a h = false) → (l.flatMap fun a => if backEdge g d a h then (g.succs a).filter (· == h) else []).length = 0) ∧
        ∀ e ∈ l, backEdge g d e h = true → ((l.flatMap fun a => if backEdge g d a h then (g.succs a).filter (· == h) else []).length = 1 ↔
          ((g.succs e).filter (· == h)).length = 1 ∧ ∀ a ∈ l, backEdge g d a h = true → a = e) := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨fun _ => rfl, fun e he => by cases he⟩
      | cons x l ih =>
        intro hn hl
        rw [List.nodup_cons] at hn
        obtain ⟨ih1, ih2⟩ := ih hn.2 fun a ha => hl a (by simp [ha])
        refine ⟨fun h2 => ?_, fun e he hb => ?_⟩
        · rw [List.flatMap_cons, List.length_append, h2 x (by simp), ih1 fun a ha => h2 a (by simp [ha])]; rfl
        · rw [List.flatMap_cons, List.length_append]
          rcases List.mem_cons.mp he with rfl | he
          · rw [ite_eq_left hb]
            have hp := hpos e (hl e (by simp)) hb
            constructor
            · intro h2
              have h3 : (l.flatMap fun a => if backEdge g d a h then (g.succs a).filter (· == h) else []).length = 0 := by omega
              refine ⟨by omega, fun a ha hba => ?_⟩
              rcases List.mem_cons.mp ha with rfl | ha
              · rfl
              · exfalso
                have h4 := List.length_eq_zero_iff.mp h3
                rw [List.flatMap_eq_nil_iff] at h4
                have h5 := h4 a ha
                rw [ite_eq_left hba] at h5
                have h6 := hpos a (hl a (by simp [ha])) hba
                rw [h5] at h6; cases h6
            · rintro ⟨h2, h3⟩
              rw [h2, ih1 fun a ha => ?_]
              cases hba : backEdge g d a h with
              | false => rfl
              | true => exact absurd (h3 a (by simp [ha]) hba ▸ ha) hn.1
          · by_cases hbx : backEdge g d x h = true
            · have hxe : x ≠ e := fun h => hn.1 (h ▸ he)
              rw [ite_eq_left hbx]
              have hp := hpos x (hl x (by simp)) hbx
              constructor
              · intro h2
                have h4 : (l.flatMap fun a => if backEdge g d a h then (g.succs a).filter (· == h) else []).length = 0 := by omega
                have h4 := List.length_eq_zero_iff.mp h4
                rw [List.flatMap_eq_nil_iff] at h4
                have h5 := h4 e he
                rw [ite_eq_left hb] at h5
                have h6 := hpos e (hl e (by simp [he])) hb
                rw [h5] at h6; cases h6
              · rintro ⟨-, h3⟩; exact absurd (h3 x (by simp) hbx) hxe
            · rw [ite_eq_right hbx, List.length_nil, Nat.zero_add, ih2 e he hb]
              refine and_congr_right fun _ => ⟨fun h3 a ha hba => ?_, fun h3 a ha => h3 a (by simp [ha])⟩
              rcases List.mem_cons.mp ha with rfl | ha
              · exact absurd hba hbx
              · exact h3 a ha hba
    obtain ⟨hz, he⟩ := hlen (R g d) hR fun _ h => h
    revert hbn hm hback
    generalize (factsOf g p).backs (p h) = l
    intro hm hback hbn
    match l, hm, hback, hbn with
    | [], hm, _, _ =>
      rw [hz fun a ha => by
        rw [← Bool.not_eq_true]; exact fun hb => absurd ((hm a (mem_labels ha)).mpr ⟨ha, hb⟩) (by simp)]
      simp
    | [i], hm, hback, _ =>
      obtain ⟨e, he', rfl, hb⟩ := hback i (by simp)
      simp only [beq_iff_eq]
      rw [hcount e he', he e he' hb]
      refine ⟨fun h => ⟨h, fun a ha hba => ?_⟩, fun h => h.1⟩
      exact H.inj a e (mem_labels ha) (mem_labels he') (List.mem_singleton.mp ((hm a (mem_labels ha)).mpr ⟨ha, hba⟩))
    | i :: j :: l, _, hback, hbn =>
      obtain ⟨e, he', rfl, hb⟩ := hback i (by simp)
      obtain ⟨e', he'', rfl, hb'⟩ := hback j (by simp)
      simp only [Bool.false_eq_true, false_iff]
      rw [he e he' hb]
      rintro ⟨-, h3⟩
      rw [h3 e' he'' hb'] at hbn
      simp at hbn
  exact ⟨fun h a ha => (key a ha).mp (h a (L_of_loops ha) ha), fun h a _ ha => (key a ha).mpr (h a ha)⟩

theorem oneBack_of (h : (factsOf g p).oneBackEdge = true) : OneBack g p d := by
  rw [Facts.oneBackEdge, (H.loops_rep hd).all] at h
  intro a ha
  have h1 := h a (L_of_loops ha) ha
  split at h1
  · rename_i e he
    obtain ⟨b, hb, h2, -⟩ := (H.mem_backs hd (L_of_loops ha)).mp (he ▸ List.mem_singleton.mpr rfl)
    exact ⟨b, hb, h2 ▸ he⟩
  · cases h1

/-! ## Rules about constructs -/

omit H hd in
theorem orList_rep {f : Nat → Nat} {l : List Id} {Q : Id → Id → Prop} (hf : ∀ b ∈ l, Rep (· ∈ g.labels) p (f (p b)) (Q b)) :
    Rep (· ∈ g.labels) p (orAll f (l.map p) 0) fun h => ∃ b ∈ l, Q b h := by
  intro i
  simp only [testBit_orAll, Nat.zero_testBit, Bool.false_or, List.any_map, List.any_eq_true, Function.comp]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, h2, h3⟩ := (hf b hb i).mp h
    exact ⟨a, ha, h2, b, hb, h3⟩
  · rintro ⟨a, ha, h2, b, hb, h3⟩
    exact ⟨b, hb, (hf b hb i).mpr ⟨a, ha, h2, h3⟩⟩

omit hd in
theorem mergeOut_rep {a : Id} (ha : a ∈ g.labels) :
    Rep (· ∈ g.labels) p ((factsOf g p).mergeOut (nodeOf g p a)) fun h => ∃ b ∈ g.succs a, g.mergeOf h = some b :=
  orList_rep fun _ hb => H.mergeInv_rep (H.succ_mem ha hb)

omit hd in
theorem contOut_rep {a : Id} (ha : a ∈ g.labels) :
    Rep (· ∈ g.labels) p ((factsOf g p).contOut (nodeOf g p a)) fun h => ∃ b ∈ g.succs a, g.contOf h = some b :=
  orList_rep fun _ hb => H.contInv_rep (H.succ_mem ha hb)

variable (h1 : OneBack g p d)
include h1

theorem contDomBack_iff : (factsOf g p).contDomBack = true ↔ ContinueTargetStructurallyDominatesBackEdge g d (mkCtx g d) := by
  rw [Facts.contDomBack, H.forLoops hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  obtain ⟨e, he, h2, h3⟩ := H.back_unique hd h1 ha
  rw [mem_toList]
  simp only [nodeOf, all_map?, h2, List.all_cons, List.all_nil, Bool.and_true]
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  rw [H.sdom_eq hd (H.cont_mem (L_of_loops ha) hm) (mem_labels he)]
  exact ⟨fun h b hb hbk => (h3 b hb).mp hbk ▸ h, fun h => h e he ((h3 e he).mpr rfl)⟩

theorem backPostDomCont_iff : (factsOf g p).backPostDomCont = true ↔ BackEdgeStructurallyPostDominatesContinueTarget g d (mkCtx g d) := by
  rw [Facts.backPostDomCont, H.forLoops hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  obtain ⟨e, he, h2, h3⟩ := H.back_unique hd h1 ha
  rw [mem_toList]
  simp only [nodeOf, all_map?, h2, List.isEmpty_cons, Bool.false_or]
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  rw [H.spdom_eq hd h1 ha he ((h3 e he).mpr rfl) (H.cont_mem (L_of_loops ha) hm)]
  exact ⟨fun h b hb hbk => (h3 b hb).mp hbk ▸ h, fun h => h e he ((h3 e he).mpr rfl)⟩

theorem breaks_iff {out : Node → Nat} {X : Id → Option Id}
    (ho : ∀ a ∈ g.labels, Rep (· ∈ g.labels) p (out (nodeOf g p a)) fun h => ∃ b ∈ g.succs a, X h = some b) :
    (factsOf g p).breaks out = true ↔ ∀ b ∈ R g d, ∀ l ∈ innermostLoop (mkCtx g d) b, ∀ o ∈ loops g d, o ≠ l → (mkCtx g d).loopC o l = true →
      ∀ m ∈ (X o).toList, isEdge g b m = false := by
  rw [Facts.breaks, H.forR hd]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  have hbL := mem_labels hb
  have hO := (ho b hbL).and (H.loops_rep hd) H.inj
  dsimp only
  rw [Bool.or_eq_true, none?_iff hO, show (nodeOf g p b).pos = p b from rfl, (H.innerLoop_rep hd h1 hbL).all]
  have hl : ∀ l ∈ g.labels, none? (diff ((factsOf g p).loopSig (p l)) (bit (p l)) &&& (out (nodeOf g p b) &&& (factsOf g p).loops)) = true ↔ _ :=
    fun l hl => none?_iff (((H.loopSig_rep hd h1 hl).diff (Rep.bit hl) H.inj).and hO H.inj)
  constructor
  · intro h l hli o ho' hne hc m hm
    have hlL : l ∈ g.labels := L_of_loops (mem_innermostOf.mp hli).1.1
    rw [← Bool.not_eq_true, isEdge_iff]
    intro he
    rcases h with h | h
    · exact h o (L_of_loops ho') ⟨⟨m, he, by simpa using hm⟩, ho'⟩
    · exact (hl l hlL).mp (h l hlL hli) o (L_of_loops ho') ⟨⟨hc, hne⟩, ⟨m, he, by simpa using hm⟩, ho'⟩
  · intro h
    refine .inr fun l hlL hli => (hl l hlL).mpr ?_
    rintro o _ ⟨⟨hc, hne⟩, ⟨m, he, hm⟩, ho'⟩
    have := h l hli o ho' hne hc m (by simp [hm])
    rw [← Bool.not_eq_true, isEdge_iff] at this
    exact this he

theorem validBreak_iff : (factsOf g p).validBreak = true ↔ ValidBreakBlock g (mkCtx g d) :=
  H.breaks_iff hd h1 (X := g.mergeOf) fun _ ha => H.mergeOut_rep ha

theorem validContinue_iff : (factsOf g p).validContinue = true ↔ ValidContinueBlock g (mkCtx g d) :=
  H.breaks_iff hd h1 (X := g.contOf) fun _ ha => H.contOut_rep ha

theorem validOuterSwitch_iff : (factsOf g p).validOuterSwitch = true ↔ ValidBranchToOuterOpSwitchMerge g (mkCtx g d) := by
  rw [Facts.validOuterSwitch, H.forR hd]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  have hbL := mem_labels hb
  have hO := (H.mergeOut_rep hbL).and (H.switches_rep hd) H.inj
  have hS := (H.selSig_rep hd h1 hbL).and (H.switches_rep hd) H.inj
  dsimp only
  rw [Bool.or_eq_true, none?_iff hO, show (nodeOf g p b).pos = p b from rfl, hS.all]
  have hl := fun s (hs : s ∈ g.labels) => none?_iff ((H.innerSwitch_rep hd h1 hbL).diff (Rep.bit hs) H.inj)
  have hl' := fun s (hs : s ∈ g.labels) => none?_iff (((H.selSig_rep hd h1 hs).diff (Rep.bit hs) H.inj).and hO H.inj)
  constructor
  · rintro h s hs hc ⟨i, hi, hne⟩ x hx hxs hxc m hm
    have hsL := L_of_switches hs
    have hxL := L_of_switches hx
    rw [← Bool.not_eq_true, isEdge_iff]
    intro he
    have hm' : g.mergeOf x = some m := by simpa using hm
    rcases h with h | h
    · exact h x hxL ⟨⟨m, he, hm'⟩, hx⟩
    · have h2 := h s hsL ⟨hc, hs⟩
      rw [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact (hl s hsL).mp h2 i (L_of_switches (mem_innermostOf.mp hi).1.1) ⟨hi, hne⟩
      · exact (hl' s hsL).mp h2 x hxL ⟨⟨hxc, hxs⟩, ⟨m, he, hm'⟩, hx⟩
  · intro h
    refine .inr fun s hsL ⟨hc, hs⟩ => ?_
    rw [Bool.or_eq_true]
    by_cases hi : ∃ i ∈ innermostSwitch (mkCtx g d) b, i ≠ s
    · refine .inr ((hl' s hsL).mpr ?_)
      rintro x _ ⟨⟨hxc, hxs⟩, ⟨m, he, hm⟩, hx⟩
      have := h s hs hc hi x hx hxs hxc m (by simp [hm])
      rw [← Bool.not_eq_true, isEdge_iff] at this
      exact this he
    · exact .inl ((hl s hsL).mpr fun i _ ⟨h2, h3⟩ => hi ⟨i, h2, h3⟩)

theorem branchesBetween_iff : (factsOf g p).branchesBetween = true ↔ BranchesBetweenConstructs g (mkCtx g d) := by
  rw [Facts.branchesBetween, H.forR hd]
  have hq := inPart_inj H.inj H.lt'
  have key : ∀ a ∈ R g d, ∀ b ∈ g.succs a, none? (diff (at0 (factsOf g p).sig (p b)) (at0 (factsOf g p).sig (p a) ||| spread (g.blocks.length + 1) (bit (p b)))) = true ↔
      ∀ k h, InC g d (k, h) b → ¬ InC g d (k, h) a → h = b := by
    intro a ha b hb
    have hbL := H.succ_mem (mem_labels ha) hb
    rw [none?, beq_iff_eq, ((H.sig_rep hd h1 hbL).diff ((H.sig_rep hd h1 (mem_labels ha)).or (spread_rep (w := g.blocks.length + 1) (Rep.bit (dom := (· ∈ g.labels)) hbL))) hq).eq_zero]
    constructor
    · intro h k x h2 h3
      apply Classical.byContradiction
      intro hne
      exact h (k, x) (mem_labels (family_reach hd h2).1) ⟨h2, fun h4 => h4.elim h3 fun h5 => hne h5.2⟩
    · rintro h ⟨k, x⟩ _ ⟨h2, h3⟩
      exact h3 (.inr ⟨h2.lt, h k x h2 fun h4 => h3 (.inl h4)⟩)
  constructor
  · intro h x hx l hl a ha hal b hb hbl
    obtain ⟨k, hk, hx', rfl⟩ := mem_constructsAt.mp hl
    have h2 := h a ha
    simp only [nodeOf, List.all_map, List.all_eq_true, Function.comp] at h2
    have h3 := (key a ha b hb).mp (h2 b hb) k x
    simp only [List.mem_filter] at hal hbl
    exact (h3 ⟨hx', hbl.1, hbl.2⟩ fun h4 => hal ⟨ha, h4.2.2⟩).symm
  · intro h a ha
    simp only [nodeOf, List.all_map, List.all_eq_true, Function.comp]
    intro b hb
    refine (key a ha b hb).mpr fun k x h2 h3 => ?_
    have hxR := (family_reach hd h2).1
    have hCH : x ∈ (mkCtx g d).constructHeaders := by
      refine mem_constructHeaders.mpr ⟨hxR, ?_⟩
      have h4 := h2.1
      have hlt := h2.lt
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp only at hlt; omega
      rcases this with rfl | rfl | rfl | rfl <;> simp only [family] at h4
      · -- a loop header has a merge block
        obtain ⟨-, c, hc⟩ := mem_loops.mp h4
        refine .inl (mem_headers.mpr ⟨hxR, ?_⟩)
        exact merge_of_cont hc
      · exact .inl (List.mem_filter.mp h4).1
      · exact .inr (.inl h4)
      · exact .inr (.inr h4)
    refine (h x hCH _ (mem_constructsAt.mpr ⟨k, h2.lt, h2.1, rfl⟩) a ha (fun h4 => h3 ⟨h2.1, ha, (List.mem_filter.mp h4).2⟩) b hb
      (List.mem_filter.mpr ⟨h2.2.1, h2.2.2⟩)).symm

theorem branchToCont_iff : (factsOf g p).branchToCont = true ↔ BranchToContinue g d (mkCtx g d) := by
  rw [Facts.branchToCont, H.forLoops hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have haL := L_of_loops ha
  rw [mem_toList]
  simp only [nodeOf, all_map?]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  have hcL := H.cont_mem haL hc
  rw [Bool.or_eq_true, beq_iff_eq, H.eq_iff haL hcL, ((H.preds_rep hcL).and (H.R_rep hd) H.inj).all]
  have key : ∀ e ∈ R g d, c ∈ g.succs e → ((((factsOf g p).loopSig (p e)).testBit (p a) || (factsOf g p).sdom (p c) (p e)) = true ↔
      ((mkCtx g d).loopC a e = false → backEdge g d e c = true)) := by
    intro e he hce
    rw [Bool.or_eq_true, (H.loopSig_rep hd h1 (mem_labels he)).at_ H.inj haL, H.sdom_eq hd hcL (mem_labels he), backEdge, isEdge,
      List.contains_iff_mem.mpr hce, Bool.true_and]
    cases (mkCtx g d).loopC a e <;> simp
  constructor
  · intro h hne e he hl hce
    rw [isEdge_iff] at hce
    exact (key e he hce).mp ((h.resolve_left hne) e (mem_labels he) ⟨hce, he⟩) hl
  · intro h
    by_cases hac : a = c
    · exact .inl hac
    · exact .inr fun e _ ⟨hce, he⟩ => (key e he hce).mpr fun hl => h hac e he hl (isEdge_iff.mpr hce)

theorem containsHeader_iff : (factsOf g p).containsHeader = true ↔ ConstructContainsAnotherHeader g (mkCtx g d) := by
  rw [Facts.containsHeader, H.forHeaders hd]
  have hq := inPart_inj H.inj H.lt'
  have key : ∀ i ∈ headers g d, (((nodeOf g p i).merge.all fun m => none? (diff (at0 (factsOf g p).sig (nodeOf g p i).pos) (at0 (factsOf g p).sig m |||
      (bit (nodeOf g p i).pos ||| bit (nodeOf g p i).pos <<< (factsOf g p).w |||
        (match (nodeOf g p i).cont with | some c => bit c | none => 0) <<< (2 * (factsOf g p).w))))) = true) ↔
      ∀ m, g.mergeOf i = some m → ∀ k h, InC g d (k, h) i → ¬ (k = 0 ∧ h = i) → ¬ (k = 1 ∧ h = i) → ¬ (k = 2 ∧ g.contOf i = some h) → InC g d (k, h) m := by
    intro i hi
    have hiL := L_of_headers hi
    simp only [nodeOf, all_map?]
    refine forall_congr' fun m => forall_congr' fun hm => ?_
    have hmL := H.merge_mem hiL hm
    have hc : Rep (· ∈ g.labels) p (match (g.contOf i).map p with | some c => bit c | none => 0) fun h => g.contOf i = some h := by
      cases hc : g.contOf i with
      | none => exact Rep.zero.congr fun _ _ => by simp
      | some c => exact (Rep.bit (H.cont_mem hiL hc)).congr fun h _ => by simp [eq_comm]
    have s0 := Rep.shift (g.blocks.length + 1) 0 (Rep.bit (dom := (· ∈ g.labels)) (p := p) hiL)
    have s1 := Rep.shift (g.blocks.length + 1) 1 (Rep.bit (dom := (· ∈ g.labels)) (p := p) hiL)
    rw [Nat.zero_mul, Nat.shiftLeft_zero] at s0
    rw [Nat.one_mul] at s1
    have hown := (s0.or s1).or (Rep.shift (g.blocks.length + 1) 2 hc)
    have hz := ((H.sig_rep hd h1 hiL).diff ((H.sig_rep hd h1 hmL).or hown) hq).eq_zero
    rw [none?, beq_iff_eq]
    refine hz.trans ?_
    constructor
    · intro h k x h2 h3 h4 h5
      apply Classical.byContradiction
      intro hn
      exact h (k, x) (mem_labels (family_reach hd h2).1) ⟨h2, fun h6 => h6.elim hn fun h7 => h7.elim (fun h8 => h8.elim h3 h4) h5⟩
    · rintro h ⟨k, x⟩ _ ⟨h2, h3⟩
      exact h3 (.inl (h k x h2 (fun h4 => h3 (.inr (.inl (.inl h4)))) (fun h4 => h3 (.inr (.inl (.inr h4)))) (fun h4 => h3 (.inr (.inr h4)))))
  have hR : ∀ i ∈ headers g d, i ∈ R g d := fun i hi => (mem_headers.mp hi).1
  constructor
  · intro h
    have hk : ∀ i ∈ headers g d, ∀ m ∈ (g.mergeOf i).toList, _ := fun i hi m hm => (key i hi).mp (h i hi) m (by simpa using hm)
    refine ⟨?_, ?_, ?_⟩
    · intro q hq' i hi hne hiq m hm
      simp only [mkCtx, List.mem_append, List.mem_map] at hq'
      rcases hq' with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have h2 := hk i hi m hm 0 x ⟨hx, hR i hi, (List.mem_filter.mp hiq).2⟩ (fun h => hne h.2.symm) (fun h => hne h.2.symm) (by simp)
        exact List.mem_filter.mpr h2.2
      · have h2 := hk i hi m hm 1 x ⟨hx, hR i hi, (List.mem_filter.mp hiq).2⟩ (fun h => hne h.2.symm) (fun h => hne h.2.symm) (by simp)
        exact List.mem_filter.mpr h2.2
    · intro q hq' i hi hne hiq m hm
      simp only [mkCtx, List.mem_map, List.mem_eraseDups] at hq'
      obtain ⟨x, hx, rfl⟩ := hq'
      have h2 := hk i hi m hm 2 x ⟨hx, hR i hi, (List.mem_filter.mp hiq).2⟩ (by simp) (by simp) (fun h => by simp [isContOf, h.2] at hne)
      exact List.mem_filter.mpr h2.2
    · intro q hq' i hi hiq m hm
      simp only [mkCtx, List.mem_map, List.mem_eraseDups] at hq'
      obtain ⟨x, hx, rfl⟩ := hq'
      have h2 := hk i hi m hm 3 x ⟨hx, hR i hi, (List.mem_filter.mp hiq).2⟩ (by simp) (by simp) (by simp)
      exact List.mem_filter.mpr h2.2
  · rintro ⟨hA, hB, hC⟩ i hi
    refine (key i hi).mpr fun m hm k x h2 h3 h4 h5 => ?_
    have hm' : m ∈ (g.mergeOf i).toList := by simp [hm]
    have hlt := h2.lt
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp only at hlt; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨h2.1, List.mem_filter.mp (hA (x, (R g d).filter (loopConstruct g d x)) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, h2.1, rfl⟩))) i hi
        (fun h => h3 ⟨rfl, h.symm⟩) (List.mem_filter.mpr h2.2) m hm')⟩
    · exact ⟨h2.1, List.mem_filter.mp (hA (x, (R g d).filter (selectionConstruct g d x)) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x, h2.1, rfl⟩))) i hi
        (fun h => h4 ⟨rfl, h.symm⟩) (List.mem_filter.mpr h2.2) m hm')⟩
    · exact ⟨h2.1, List.mem_filter.mp (hB (x, (R g d).filter (continueConstruct g d x)) (List.mem_map.mpr ⟨x, List.mem_eraseDups.mpr h2.1, rfl⟩) i hi
        (by rw [← Bool.not_eq_true, isContOf, beq_iff_eq]; exact fun h => h5 ⟨rfl, h⟩) (List.mem_filter.mpr h2.2) m hm')⟩
    · exact ⟨h2.1, List.mem_filter.mp (hC (x, (R g d).filter (caseConstruct g d x)) (List.mem_map.mpr ⟨x, List.mem_eraseDups.mpr h2.1, rfl⟩) i hi
        (List.mem_filter.mpr h2.2) m hm')⟩

/-! ## Rules about switches -/

theorem aroundCases_rep {h : Id} (hh : h ∈ loops g d) : Rep (· ∈ g.labels) p ((factsOf g p).aroundCases (p h)) fun x =>
    ∃ s ∈ switches g d, (∃ t ∈ cases g s, ∀ y ∈ R g d, (mkCtx g d).loopC h y = true → (mkCtx g d).caseC t y = true) ∧
      ((mkCtx g d).selC x s = true ∧ x ∈ switches g d) ∧ ¬ x = s := by
  have h2 := H.above_spec hd h1 (c := (0, h)) (L_of_loops hh)
  have hk : inPart (g.blocks.length + 1) p (0, h) = p h := by simp [inPart]
  rw [hk] at h2
  have hc : ∀ s ∈ g.labels, (factsOf g p).inCaseOf (p h) (nodeOf g p s) = true ↔
      s ∈ switches g d ∧ ∃ t ∈ cases g s, ∀ y ∈ R g d, (mkCtx g d).loopC h y = true → (mkCtx g d).caseC t y = true := by
    intro s hs
    rw [Facts.inCaseOf, H.cases_nodeOf hs, Bool.and_eq_true, show (nodeOf g p s).pos = p s from rfl, (H.switches_rep hd).at_ H.inj hs, List.any_map, List.any_eq_true]
    refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun ht => ?_
    have htL := H.succ_mem hs (mem_cases.mp ht).1
    simp only [Function.comp, loopC_iff, caseC_iff]
    split at h2
    · rename_i h3
      rw [h3]
      simp only [true_iff]
      exact fun y _ hy => absurd hy (h2 y)
    · rename_i r h3
      rw [h3]
      refine (h2.2.at_ (inPart_inj H.inj H.lt') (a := (3, t)) htL).trans ⟨fun h4 y _ => h4 y, fun h4 y hy => h4 y hy.2.1 hy⟩
  intro i
  have hN : (factsOf g p).nodes = g.labels.map (nodeOf g p) := rfl
  simp only [Facts.aroundCases, testBit_orAll, Nat.zero_testBit, Bool.false_or, hN, List.any_map, List.any_eq_true, Function.comp]
  constructor
  · rintro ⟨s, hs, h3⟩
    split at h3
    · rename_i h4
      obtain ⟨h5, h6⟩ := (hc s hs).mp h4
      obtain ⟨x, hx, h7, h8⟩ := (((H.selSig_rep hd h1 hs).and (H.switches_rep hd) H.inj).diff (Rep.bit hs) H.inj i).mp h3
      exact ⟨x, hx, h7, s, h5, h6, h8⟩
    · simp at h3
  · rintro ⟨x, hx, h7, s, h5, h6, h8⟩
    have hs := L_of_switches h5
    refine ⟨s, hs, ?_⟩
    rw [ite_eq_left ((hc s hs).mpr ⟨h5, h6⟩)]
    exact (((H.selSig_rep hd h1 hs).and (H.switches_rep hd) H.inj).diff (Rep.bit hs) H.inj i).mpr ⟨x, hx, h7, h8⟩

theorem invalidOuterSwitch_iff : (factsOf g p).invalidOuterSwitch = true ↔ InvalidBranchToOuterOpSwitchMerge g (mkCtx g d) := by
  have ht : ∀ h ∈ loops g d, at0 (table id (factsOf g p).aroundCases (elems (factsOf g p).loops)) (p h) = (factsOf g p).aroundCases (p h) := by
    intro h hh
    have := get?_table (p := id) (f := (factsOf g p).aroundCases) (l := elems (factsOf g p).loops) (fun x _ y _ hxy => by rw [show x = y from hxy])
      (x := p h) (mem_elems.mpr (((H.loops_rep hd).at_ H.inj (L_of_loops hh)).mpr hh))
    simp only [id] at this
    simp only [at0, this]
  rw [Facts.invalidOuterSwitch, Bool.or_eq_true, none?_iff (H.switches_rep hd)]
  dsimp only
  rw [H.forR hd]
  have key : ∀ b ∈ R g d, (none? ((factsOf g p).mergeOut (nodeOf g p b)) || (elems ((factsOf g p).loopSig (nodeOf g p b).pos)).all fun h =>
      none? (at0 (table id (factsOf g p).aroundCases (elems (factsOf g p).loops)) h &&& (factsOf g p).mergeOut (nodeOf g p b))) = true ↔
      ∀ h ∈ loops g d, (mkCtx g d).loopC h b = true → ∀ x ∈ g.labels, (∃ s ∈ switches g d,
        (∃ t ∈ cases g s, ∀ y ∈ R g d, (mkCtx g d).loopC h y = true → (mkCtx g d).caseC t y = true) ∧
        ((mkCtx g d).selC x s = true ∧ x ∈ switches g d) ∧ ¬ x = s) → ∀ m ∈ g.succs b, g.mergeOf x ≠ some m := by
    intro b hb
    have hbL := mem_labels hb
    rw [Bool.or_eq_true, none?_iff (H.mergeOut_rep hbL), show (nodeOf g p b).pos = p b from rfl, (H.loopSig_rep hd h1 hbL).all]
    constructor
    · intro h l hl hlb x hx hxs m hm hxm
      rcases h with h | h
      · exact h x hx ⟨m, hm, hxm⟩
      · have h2 := h l (L_of_loops hl) hlb
        rw [ht l hl, none?_iff ((H.aroundCases_rep hd h1 hl).and (H.mergeOut_rep hbL) H.inj)] at h2
        exact h2 x hx ⟨hxs, m, hm, hxm⟩
    · intro h
      refine .inr fun l hlL hlb => ?_
      have hl : l ∈ loops g d := (loopC_iff.mp hlb).1
      rw [ht l hl, none?_iff ((H.aroundCases_rep hd h1 hl).and (H.mergeOut_rep hbL) H.inj)]
      rintro x hx ⟨hxs, m, hm, hxm⟩
      exact h l hl hlb x hx hxs m hm hxm
  constructor
  · intro h b hb l hl hlb s hs hst x hx hxs hxc m hm
    rcases h with h | h
    · exact absurd hs (h s (L_of_switches hs))
    · rw [← Bool.not_eq_true, isEdge_iff]
      intro he
      exact (key b hb).mp (h b hb) l hl hlb x (L_of_switches hx) ⟨s, hs, hst, ⟨hxc, hx⟩, hxs⟩ m he (by simpa using hm)
  · intro h
    refine .inr fun b hb => (key b hb).mpr ?_
    rintro l hl hlb x _ ⟨s, hs, hst, ⟨hxc, hx⟩, hxs⟩ m he hm
    have := h b hb l hl hlb s hs hst x hx hxs hxc m (by simp [hm])
    rw [← Bool.not_eq_true, isEdge_iff] at this
    exact this he

omit H hd h1 in
theorem mem_edgesBetween {S T : Id → Bool} {e : Id × Id} : e ∈ edgesBetween g (mkCtx g d) S T ↔
    (e.1 ∈ R g d ∧ S e.1 = true) ∧ e.2 ∈ g.succs e.1 ∧ T e.2 = true := by
  obtain ⟨a, b⟩ := e
  simp only [edgesBetween, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_eraseDups, Prod.mk.injEq]
  constructor
  · rintro ⟨a', h2, b', h3, rfl, rfl⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨a, h2, b, h3, rfl, rfl⟩

theorem noBranchBetweenCases_iff : (factsOf g p).noBranchBetweenCases = true ↔ NobranchBetweenCaseConstructs g (mkCtx g d) := by
  rw [Facts.noBranchBetweenCases, H.forR hd]
  have key : ∀ a ∈ R g d, ∀ b ∈ g.succs a, (none? (diff ((factsOf g p).caseSig (p a)) ((factsOf g p).caseSig (p b))) ||
      none? (diff ((factsOf g p).caseSig (p b)) ((factsOf g p).caseSig (p a))) ||
      (elems (diff ((factsOf g p).caseSig (p a)) ((factsOf g p).caseSig (p b)))).all fun t =>
        (elems (diff ((factsOf g p).caseSig (p b)) ((factsOf g p).caseSig (p a)))).all fun u =>
          (elems (at0 (factsOf g p).owners t)).all fun s => none? (diff (at0 (factsOf g p).owners u) (bit s))) = true ↔
      ∀ t, (mkCtx g d).caseC t a = true ∧ ¬ (mkCtx g d).caseC t b = true → ∀ u, (mkCtx g d).caseC u b = true ∧ ¬ (mkCtx g d).caseC u a = true →
        ∀ s ∈ switches g d, t ∈ cases g s → ∀ s' ∈ switches g d, u ∈ cases g s' → s' = s := by
    intro a ha b hb
    have haL := mem_labels ha
    have hbL := H.succ_mem haL hb
    have hab := (H.caseSig_rep hd h1 haL).diff (H.caseSig_rep hd h1 hbL) H.inj
    have hba := (H.caseSig_rep hd h1 hbL).diff (H.caseSig_rep hd h1 haL) H.inj
    have hcL : ∀ {t x}, (mkCtx g d).caseC t x = true → t ∈ g.labels := fun h => mem_labels (family_reach hd (caseC_iff.mp h)).1
    rw [Bool.or_eq_true, Bool.or_eq_true, none?_iff hab, none?_iff hba, hab.all]
    constructor
    · rintro h t h2 u h3 s hs hts s' hs' hus
      have htL := hcL h2.1
      have huL := hcL h3.1
      rcases h with (h | h) | h
      · exact absurd h2 (h t htL)
      · exact absurd h3 (h u huL)
      · have h4 := (hba.all.mp (h t htL h2)) u huL h3
        have h5 := ((H.owners_rep hd htL).all.mp h4) s (L_of_switches hs) ⟨hs, hts⟩
        exact Classical.byContradiction fun hne =>
          (none?_iff ((H.owners_rep hd huL).diff (Rep.bit (L_of_switches hs)) H.inj)).mp h5 s' (L_of_switches hs') ⟨⟨hs', hus⟩, hne⟩
    · intro h
      refine .inr fun t htL h2 => hba.all.mpr fun u huL h3 => (H.owners_rep hd htL).all.mpr fun s hsL ⟨hs, hts⟩ => ?_
      refine (none?_iff ((H.owners_rep hd huL).diff (Rep.bit hsL) H.inj)).mpr ?_
      rintro s' _ ⟨⟨hs', hus⟩, hne⟩
      exact hne (h t h2 u h3 s hs hts s' hs' hus)
  constructor
  · intro h s hs s' hs' hne t ht u hu e he
    obtain ⟨⟨ha, h2⟩, hb, h3⟩ := mem_edgesBetween.mp he
    have h4 := h e.1 ha
    simp only [nodeOf, List.all_map, List.all_eq_true, Function.comp] at h4
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at h2 h3
    exact hne ((key e.1 ha e.2 hb).mp (h4 e.2 hb) t ⟨h2.1, h3.2⟩ u ⟨h3.1, h2.2⟩ s hs ht s' hs' hu).symm
  · intro h a ha
    simp only [nodeOf, List.all_map, List.all_eq_true, Function.comp]
    intro b hb
    refine (key a ha b hb).mpr fun t h2 u h3 s hs hts s' hs' hus => Classical.byContradiction fun hne => ?_
    refine h s hs s' hs' (fun he => hne he.symm) t hts u hus (a, b) (mem_edgesBetween.mpr ⟨⟨ha, ?_⟩, hb, ?_⟩)
    · simp [h2.1, h3.2]
    · simp [h3.1, h2.2]

omit h1 in
theorem edges_length {S T : Nat → Bool} {S' T' : Id → Bool} (hS : ∀ a ∈ R g d, S (p a) = S' a) (hT : ∀ b ∈ g.labels, T (p b) = T' b) :
    ((factsOf g p).edges S T p).length = (edgesBetween g (mkCtx g d) S' T').length := by
  have hN : (factsOf g p).nodes = g.labels.map (nodeOf g p) := rfl
  have hR : (mkCtx g d).R = g.labels.filter d.reach := rfl
  rw [Facts.edges, edgesBetween, hN, hR]
  suffices ∀ l : List Id, (∀ a ∈ l, a ∈ g.labels) →
      (((l.map (nodeOf g p)).filter fun x => (factsOf g p).reach.testBit x.pos && S x.pos).flatMap fun x => x.ids.eraseDups.filter (T ∘ p)).length =
      (((l.filter d.reach).filter S').flatMap fun a => ((g.succs a).eraseDups.filter T').map fun b => (a, b)).length from this _ fun _ h => h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hl
    have haL := hl a (by simp)
    have ih := ih fun b hb => hl b (by simp [hb])
    have hr : (factsOf g p).reach.testBit (p a) = d.reach a := by rw [Bool.eq_iff_iff]; exact (H.reach_rep hd).at_ H.inj haL
    have hT' : (g.succs a).eraseDups.filter (T ∘ p) = (g.succs a).eraseDups.filter T' :=
      List.filter_congr fun b hb => hT b (H.succ_mem haL (List.mem_eraseDups.mp hb))
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    show (List.flatMap _ (if ((factsOf g p).reach.testBit (p a) && S (p a)) = true then _ else _)).length = _
    rw [hr]
    cases hra : d.reach a with
    | false => simpa using ih
    | true =>
      rw [hS a (mem_R.mpr ⟨haL, hra⟩), ite_eq_left rfl, List.filter_cons, Bool.true_and]
      cases S' a with
      | false => simpa using ih
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih, List.length_map]
        show ((g.succs a).eraseDups.filter (T ∘ p)).length + _ = _
        rw [hT']

theorem bit_loop {h b : Id} (hh : h ∈ g.labels) (hb : b ∈ g.labels) : ((factsOf g p).loopSig (p b)).testBit (p h) = (mkCtx g d).loopC h b := by
  rw [Bool.eq_iff_iff]; exact (H.loopSig_rep hd h1 hb).at_ H.inj hh
theorem bit_sel {h b : Id} (hh : h ∈ g.labels) (hb : b ∈ g.labels) : ((factsOf g p).selSig (p b)).testBit (p h) = (mkCtx g d).selC h b := by
  rw [Bool.eq_iff_iff]; exact (H.selSig_rep hd h1 hb).at_ H.inj hh
theorem bit_case {h b : Id} (hh : h ∈ g.labels) (hb : b ∈ g.labels) : ((factsOf g p).caseSig (p b)).testBit (p h) = (mkCtx g d).caseC h b := by
  rw [Bool.eq_iff_iff]; exact (H.caseSig_rep hd h1 hb).at_ H.inj hh

omit hd h1 in
theorem bne_eq {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) : (p a != p b) = (a != b) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr (H.eq_iff ha hb)
omit hd h1 in
theorem beq_eq {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) : (p a == p b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact H.eq_iff ha hb

theorem caseOut_iff : (factsOf g p).caseOut p = true ↔ AtMostOneBranchToAnotherCaseConstruct g (mkCtx g d) := by
  rw [Facts.caseOut, H.forSwitches hd]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have hsL := L_of_switches hs
  rw [H.cases_nodeOf hsL, List.all_map, List.all_eq_true]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have htL := H.succ_mem hsL (mem_cases.mp ht).1
  rw [Function.comp, decide_eq_true_eq, H.edges_length hd (S' := (mkCtx g d).caseC t)
    (T' := fun b => (mkCtx g d).selC s b && b != s && !(mkCtx g d).caseC t b)
    (fun a ha => H.bit_case hd h1 htL (mem_labels ha)) (fun b hb => by
      show (((factsOf g p).selSig (p b)).testBit (p s) && p b != p s && !((factsOf g p).caseSig (p b)).testBit (p t)) = _
      rw [H.bit_sel hd h1 hsL hb, H.bit_case hd h1 htL hb, H.bne_eq hb hsL])]

theorem caseIn_iff : (factsOf g p).caseIn p = true ↔ CaseConstructBranchedToByAtMostOneOther g (mkCtx g d) := by
  rw [Facts.caseIn, H.forSwitches hd]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have hsL := L_of_switches hs
  rw [H.cases_nodeOf hsL, List.all_map, List.all_eq_true]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have htL := H.succ_mem hsL (mem_cases.mp ht).1
  rw [Function.comp, decide_eq_true_eq, H.edges_length hd (T' := (mkCtx g d).caseC t)
    (S' := fun a => (mkCtx g d).selC s a && a != s && !(mkCtx g d).caseC t a) (fun a ha => by
      have hb := mem_labels ha
      show (((factsOf g p).selSig (p a)).testBit (p s) && p a != p s && !((factsOf g p).caseSig (p a)).testBit (p t)) = _
      rw [H.bit_sel hd h1 hsL hb, H.bit_case hd h1 htL hb, H.bne_eq hb hsL])
    (fun a ha => H.bit_case hd h1 htL ha)]

theorem someCase_eq {t : Id} (ht : t ∈ g.labels) : (factsOf g p).someCase (p t) = (mkCtx g d).R.any ((mkCtx g d).caseC t) := by
  have h2 := H.above_spec hd h1 (c := (3, t)) ht
  show ((factsOf g p).above.get? (inPart (g.blocks.length + 1) p (3, t))).isSome = _
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [caseC_iff]
  split at h2
  · rename_i h3; rw [h3]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨b, _, hb⟩; exact h2 b hb
  · rename_i r h3; rw [h3]
    obtain ⟨⟨b, hb⟩, -⟩ := h2
    simp only [Option.isSome_some, true_iff]
    exact ⟨b, hb.2.1, hb⟩

theorem caseBranches_eq {t u : Id} (ht : t ∈ g.labels) (hu : u ∈ g.labels) :
    (factsOf g p).caseBranches (p t) (p u) = Rules.caseBranches g (mkCtx g d) t u := by
  rw [Bool.eq_iff_iff, Facts.caseBranches, (H.preds_rep hu).any, Rules.caseBranches, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h2, h3⟩
    rw [H.bit_case hd h1 ht ha] at h3
    exact ⟨a, (caseC_iff.mp h3).2.1, by rw [h3, isEdge, List.contains_iff_mem.mpr h2]; rfl⟩
  · rintro ⟨a, ha, h2⟩
    rw [Bool.and_eq_true, isEdge_iff] at h2
    exact ⟨a, mem_labels ha, h2.2, by rw [H.bit_case hd h1 ht (mem_labels ha)]; exact h2.1⟩

theorem switchOrder_iff : (factsOf g p).switchOrder p = true ↔ OrderOfOpSwitchTargetOperands g (mkCtx g d) := by
  rw [Facts.switchOrder, H.forSwitches hd]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have hsL := L_of_switches hs
  have hL := fun b (hb : b ∈ g.succs s) => H.succ_mem hsL hb
  simp only [nodeOf]
  revert hL
  cases g.succs s with
  | nil => intro _; simp
  | cons dflt tl =>
    intro hL
    have hdL := hL dflt (by simp)
    have htL := fun t (ht : t ∈ tl) => hL t (by simp [ht])
    simp only [List.head?_cons, Option.toList_some, List.mem_singleton, forall_eq, List.tail_cons, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    refine and_congr (forall_congr' fun t => ?_) Iff.rfl
    constructor
    · intro h ht u hu hne h2 h3 h4
      have h5 := h ht u hu
      rw [H.someCase_eq hd h1 (htL t ht), H.someCase_eq hd h1 (htL u hu), H.caseBranches_eq hd h1 (htL t ht) (htL u hu),
        H.caseBranches_eq hd h1 (htL t ht) hdL, H.caseBranches_eq hd h1 hdL (htL u hu), h2, h3] at h5
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.true_and] at h5
      rcases h5 with (h5 | h5) | h5
      · exact absurd h5 hne
      · exfalso
        rw [← Bool.not_eq_true] at h5
        apply h5
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
        exact h4.imp id fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩
      · exact h5
    · intro h ht u hu
      rw [H.someCase_eq hd h1 (htL t ht), H.someCase_eq hd h1 (htL u hu), H.caseBranches_eq hd h1 (htL t ht) (htL u hu),
        H.caseBranches_eq hd h1 (htL t ht) hdL, H.caseBranches_eq hd h1 hdL (htL u hu)]
      by_cases hne : t = u
      · simp [hne]
      · by_cases h2 : ((mkCtx g d).R.any ((mkCtx g d).caseC t) && (mkCtx g d).R.any ((mkCtx g d).caseC u) && (Rules.caseBranches g (mkCtx g d) t u ||
            (Rules.caseBranches g (mkCtx g d) t dflt && !tl.contains dflt && Rules.caseBranches g (mkCtx g d) dflt u))) = true
        · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h2
          have h3 := h ht u hu hne h2.1.1 h2.1.2 (h2.2.imp id fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩)
          simp [h3]
        · rw [Bool.not_eq_true] at h2
          rw [h2]; simp

/-! ## Rules about exits -/

omit hd h1 in
theorem one_target {l : List Id} (hl : ∀ b ∈ l, b ∈ g.labels) :
    (match l.map p with | [] => true | b :: l => l.all (· == b)) = true ↔ ¬ l.eraseDups.length > 1 := by
  cases l with
  | nil => simp
  | cons x t =>
    simp only [List.map_cons, List.all_map, List.all_eq_true, Function.comp, List.eraseDups_cons, List.length_cons]
    have key : (∀ y ∈ t, (p y == p x) = true) ↔ t.filter (fun b => !b == x) = [] := by
      rw [List.filter_eq_nil_iff]
      refine forall_congr' fun y => forall_congr' fun hy => ?_
      rw [H.beq_eq (hl y (by simp [hy])) (hl x (by simp))]
      cases y == x <;> simp
    rw [key]
    constructor
    · intro h; rw [h]; simp
    · intro h
      have h2 : (t.filter fun b => !b == x).eraseDups.length = 0 := by omega
      have h3 := List.length_eq_zero_iff.mp h2
      rw [List.eq_nil_iff_forall_not_mem] at h3 ⊢
      exact fun y hy => h3 y (List.mem_eraseDups.mpr hy)

theorem multipleOut_iff : (factsOf g p).multipleOut = true ↔ MultipleOutEdges g (mkCtx g d) := by
  rw [Facts.multipleOut, H.forR hd]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  have hbL := mem_labels hb
  have hh : (factsOf g p).headers.testBit (nodeOf g p b).pos = isHeader g b := by
    rw [Bool.eq_iff_iff]
    exact ((H.headers_rep hd).at_ H.inj hbL).trans (by simp [headers, hb])
  have hx : (nodeOf g p b).succ.any ((factsOf g p).exitEdge (nodeOf g p b).pos) = true ↔ ∃ x ∈ g.succs b, Rules.exitEdge g (mkCtx g d) b x = true := by
    simp only [nodeOf, List.any_map, List.any_eq_true, Function.comp]
    exact exists_congr fun x => and_congr_right fun hx => by rw [H.exitEdge_eq hd h1 hbL hx]
  have ho := H.one_target (l := g.succs b) fun x hx => H.succ_mem hbL hx
  rw [Bool.or_eq_true, Bool.or_eq_true, hh, hx]
  change (isHeader g b = true ∨ (match (g.succs b).map p with | [] => true | b :: l => l.all (· == b)) = true) ∨ _ ↔ _
  rw [ho]
  constructor
  · rintro ((h | h) | h) h2 h3
    · rw [h] at h2; cases h2
    · exact absurd h3 h
    · exact h
  · intro h
    by_cases h2 : isHeader g b = true
    · exact .inl (.inl h2)
    · by_cases h3 : (g.succs b).eraseDups.length > 1
      · exact .inr (h (by simpa using h2) h3)
      · exact .inl (.inr h3)

theorem caseFallthrough_eq {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) :
    (factsOf g p).caseFallthrough (p a) (p b) = Rules.caseFallthrough g (mkCtx g d) a b := by
  have hs : ∀ x ∈ g.labels, Rep (· ∈ g.labels) p (orAll (at0 (factsOf g p).preds) (elems (at0 (factsOf g p).inner (p x))) 0 &&& (factsOf g p).switches)
      fun s => (∃ h, h ∈ g.labels ∧ h ∈ innermostHeaders (mkCtx g d) x ∧ h ∈ g.succs s) ∧ s ∈ switches g d :=
    fun x hx => ((H.inner_rep hd h1 hx).bind (fun h hh _ => H.preds_rep hh)).and (H.switches_rep hd) H.inj
  have e1 : (!none? ((orAll (at0 (factsOf g p).preds) (elems (at0 (factsOf g p).inner (p a))) 0 &&& (factsOf g p).switches) &&&
      (orAll (at0 (factsOf g p).preds) (elems (at0 (factsOf g p).inner (p b))) 0 &&& (factsOf g p).switches))) =
      (mkCtx g d).switches.any fun s => (innermostHeaders (mkCtx g d) a).any (isEdge g s) && (innermostHeaders (mkCtx g d) b).any (isEdge g s) := by
    rw [Bool.eq_iff_iff, not_none?_iff ((hs a ha).and (hs b hb) H.inj), List.any_eq_true]
    simp only [Bool.and_eq_true, List.any_eq_true, isEdge_iff]
    constructor
    · rintro ⟨s, _, ⟨⟨h, _, h2, h3⟩, h4⟩, ⟨h', _, h5, h6⟩, _⟩; exact ⟨s, h4, ⟨h, h2, h3⟩, h', h5, h6⟩
    · rintro ⟨s, h4, ⟨h, h2, h3⟩, h', h5, h6⟩
      exact ⟨s, L_of_switches h4, ⟨⟨h, innermostHeaders_mem h2, h2, h3⟩, h4⟩, ⟨h', innermostHeaders_mem h5, h5, h6⟩, h4⟩
  have e2 : ((elems (at0 (factsOf g p).inner (p a) &&& ((factsOf g p).headers ||| (factsOf g p).conts))).any fun h =>
      (factsOf g p).inInner (at0 (factsOf g p).inner h) h (p a)) = (innermostHeaders (mkCtx g d) a).any fun h =>
      (isHeader g h || (mkCtx g d).conts.contains h) && inInnermost (mkCtx g d) (innermostHeaders (mkCtx g d) h) h a := by
    rw [Bool.eq_iff_iff, ((H.inner_rep hd h1 ha).and ((H.headers_rep hd).or (H.conts_rep hd)) H.inj).any, List.any_eq_true]
    have hc : ∀ h ∈ innermostHeaders (mkCtx g d) a, (isHeader g h || (mkCtx g d).conts.contains h) = true ↔ h ∈ headers g d ∨ h ∈ conts g d := by
      intro h hh
      have hR : h ∈ R g d := by
        simp only [innermostHeaders, List.mem_filter] at hh
        exact (mem_constructHeaders.mp hh.1.1).1
      rw [Bool.or_eq_true, List.contains_iff_mem]
      exact or_congr (by simp [headers, hR]) List.mem_eraseDups
    have hI := fun h (hh : h ∈ g.labels) => H.inInner_eq hd h1 (H.inner_rep hd h1 hh) (fun _ => innermostHeaders_mem) hh ha
    constructor
    · rintro ⟨h, hh, ⟨h2, h3⟩, h4⟩
      rw [hI h hh] at h4
      exact ⟨h, h2, by rw [Bool.and_eq_true]; exact ⟨(hc h h2).mpr h3, h4⟩⟩
    · rintro ⟨h, h2, h3⟩
      rw [Bool.and_eq_true] at h3
      have hh := innermostHeaders_mem h2
      exact ⟨h, hh, ⟨h2, (hc h h2).mp h3.1⟩, by rw [hI h hh]; exact h3.2⟩
  rw [Facts.caseFallthrough, Rules.caseFallthrough]
  dsimp only
  rw [e1, e2]

theorem allowedExit_eq {a b : Id} (ha : a ∈ R g d) (hb : b ∈ g.succs a) :
    (factsOf g p).allowedExit (p a) (p b) = Rules.allowedExit g d (mkCtx g d) a b := by
  have haL := mem_labels ha
  have hbL := H.succ_mem haL hb
  have hH := H.inner_rep hd h1 haL
  have hLs := H.innerLoop_rep hd h1 haL
  have hIc := H.innerCont_rep hd h1 haL
  have hIs := H.innerSwitch_rep hd h1 haL
  have hM := H.mergeInv_rep hbL
  have hC := H.contInv_rep hbL
  have hhL : ∀ h ∈ innermostHeaders (mkCtx g d) a, h ∈ g.labels := fun _ => innermostHeaders_mem
  have hlL : ∀ h ∈ innermostLoop (mkCtx g d) a, h ∈ g.labels := fun h hh => L_of_loops (mem_innermostOf.mp hh).1.1
  have hcL : ∀ h ∈ innermostContinue (mkCtx g d) a, h ∈ g.labels :=
    fun h hh => mem_labels (family_reach hd (contC_iff.mp (mem_innermostOf.mp hh).1.2)).1
  have hsL : ∀ h ∈ innermostSwitch (mkCtx g d) a, h ∈ g.labels := fun h hh => L_of_switches (mem_innermostOf.mp hh).1.1
  have hB : Rep (· ∈ g.labels) p (keepIf (fun l => (factsOf g p).sdom l (p a)) (orAll bit (((factsOf g p).succ.get? (p a)).getD []) 0 &&& (factsOf g p).loops))
      fun l => l ∈ loops g d ∧ backEdge g d a l = true := by
    rw [H.succ_at haL, Option.getD_some]
    refine (keepIf_rep ((orList_rep (Q := fun x l => l = x) fun x hx => Rep.bit (H.succ_mem haL hx)).and (H.loops_rep hd) H.inj)).congr fun l hl => ?_
    rw [H.sdom_eq hd hl haL, backEdge, Bool.and_eq_true, isEdge_iff]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, h2⟩, h3⟩; exact ⟨h2, hx, h3⟩
    · rintro ⟨h2, hx, h3⟩; exact ⟨⟨⟨l, hx, rfl⟩, h2⟩, h3⟩
  have e1 : (!none? (at0 (factsOf g p).inner (p a) &&& at0 (factsOf g p).mergeInv (p b))) = (innermostHeaders (mkCtx g d) a).any (isMergeOf g · b) := by
    rw [Bool.eq_iff_iff, not_none?_iff (hH.and hM H.inj), List.any_eq_true]
    simp only [isMergeOf, beq_iff_eq]
    exact ⟨fun ⟨h, _, h2, h3⟩ => ⟨h, h2, h3⟩, fun ⟨h, h2, h3⟩ => ⟨h, hhL h h2, h2, h3⟩⟩
  have e2 : none? (diff (at0 (factsOf g p).inner (p a)) (factsOf g p).conts) = (innermostHeaders (mkCtx g d) a).all (mkCtx g d).conts.contains := by
    rw [Bool.eq_iff_iff, none?_iff (hH.diff (H.conts_rep hd) H.inj), List.all_eq_true]
    simp only [List.contains_iff_mem]
    exact ⟨fun h x hx => List.mem_eraseDups.mpr (Classical.byContradiction fun hn => h x (hhL x hx) ⟨hx, hn⟩),
      fun h x _ hx => hx.2 (List.mem_eraseDups.mp (h x hx.1))⟩
  have hct : ∀ {s : Nat} {hs : List Id} (hr : Rep (· ∈ g.labels) p s (· ∈ hs)) (_ : ∀ h ∈ hs, h ∈ g.labels), ∀ l ∈ loops g d,
      s.testBit (at0 (factsOf g p).contOf (p l)) = true ↔ hs.any (isContOf g l) = true := by
    intro s hs hr hsL l hl
    obtain ⟨-, c, hc⟩ := mem_loops.mp hl
    rw [H.contOf_at (L_of_loops hl) hc, hr.at_ H.inj (H.cont_mem (L_of_loops hl) hc), List.any_eq_true]
    simp only [isContOf, hc, beq_iff_eq, Option.some.injEq]
    exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨x, hx, h⟩ => h ▸ hx⟩
  have e3 : ((elems (keepIf (fun l => (factsOf g p).sdom l (p a)) (orAll bit (((factsOf g p).succ.get? (p a)).getD []) 0 &&& (factsOf g p).loops) &&&
      at0 (factsOf g p).mergeInv (p b))).any fun l => (at0 (factsOf g p).inner (p a)).testBit (at0 (factsOf g p).contOf l)) =
      (mkCtx g d).loops.any fun l => (innermostHeaders (mkCtx g d) a).any (isContOf g l) && backEdge g d a l && isMergeOf g l b := by
    rw [Bool.eq_iff_iff, (hB.and hM H.inj).any, List.any_eq_true]
    simp only [Bool.and_eq_true, isMergeOf, beq_iff_eq]
    constructor
    · rintro ⟨l, _, ⟨⟨h2, h3⟩, h4⟩, h5⟩; exact ⟨l, h2, ⟨(hct hH hhL l h2).mp h5, h3⟩, h4⟩
    · rintro ⟨l, h2, ⟨h5, h3⟩, h4⟩; exact ⟨l, L_of_loops h2, ⟨⟨h2, h3⟩, h4⟩, (hct hH hhL l h2).mpr h5⟩
  have e4 : ((keepIf (fun l => (factsOf g p).sdom l (p a)) (orAll bit (((factsOf g p).succ.get? (p a)).getD []) 0 &&& (factsOf g p).loops)).testBit (p b) &&
      ((factsOf g p).innerCont (p a)).testBit (at0 (factsOf g p).contOf (p b))) =
      (mkCtx g d).loops.any fun l => (innermostContinue (mkCtx g d) a).any (isContOf g l) && backEdge g d a l && l == b := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, hB.at_ H.inj hbL, List.any_eq_true]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨b, h2, ⟨(hct hIc hcL b h2).mp h4, h3⟩, rfl⟩
    · rintro ⟨l, h2, ⟨h4, h3⟩, rfl⟩; exact ⟨⟨h2, h3⟩, (hct hIc hcL l h2).mpr h4⟩
  have e5 : none? (keepIf (fun l => (factsOf g p).sdom l (p a)) (orAll bit (((factsOf g p).succ.get? (p a)).getD []) 0 &&& (factsOf g p).loops)) =
      !(mkCtx g d).loops.any (backEdge g d a) := by
    rw [Bool.eq_iff_iff, none?_iff hB, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
    exact ⟨fun h ⟨l, h2, h3⟩ => h l (L_of_loops h2) ⟨h2, h3⟩, fun h l _ ⟨h2, h3⟩ => h ⟨l, h2, h3⟩⟩
  -- an element of `xs` inside one of `ys`
  have hin : ∀ {s t : Nat} {xs ys : List Id} {sig : Nat → Nat} {C : Id → Id → Bool} (_ : Rep (· ∈ g.labels) p s (· ∈ xs)) (_ : ∀ x ∈ xs, x ∈ g.labels)
      (_ : Rep (· ∈ g.labels) p t (· ∈ ys)) (_ : ∀ y ∈ ys, y ∈ g.labels) (_ : ∀ x ∈ g.labels, Rep (· ∈ g.labels) p (sig (p x)) fun h => C h x = true),
      ((elems s).any fun l => !none? (sig l &&& t)) = xs.any fun x => ys.any fun y => C y x := by
    intro s t xs ys sig C hs hxL ht hyL hC
    rw [Bool.eq_iff_iff, hs.any, List.any_eq_true]
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h2, h3⟩
      obtain ⟨y, _, h4, h5⟩ := (not_none?_iff ((hC x hx).and ht H.inj)).mp h3
      exact ⟨x, h2, y, h5, h4⟩
    · rintro ⟨x, h2, y, h5, h4⟩
      exact ⟨x, hxL x h2, h2, (not_none?_iff ((hC x (hxL x h2)).and ht H.inj)).mpr ⟨y, hyL y h5, h4, h5⟩⟩
  have e6 : none? ((factsOf g p).innerCont (p a)) = (innermostContinue (mkCtx g d) a).isEmpty := isEmpty_iff_rep hIc hcL
  have e7 : none? ((factsOf g p).innerLoop (p a)) = (innermostLoop (mkCtx g d) a).isEmpty := isEmpty_iff_rep hLs hlL
  have e8 : (!none? ((factsOf g p).innerLoop (p a) &&& (at0 (factsOf g p).mergeInv (p b) ||| at0 (factsOf g p).contInv (p b)))) =
      (innermostLoop (mkCtx g d) a).any fun l => isMergeOf g l b || isContOf g l b := by
    rw [Bool.eq_iff_iff, not_none?_iff (hLs.and (hM.or hC) H.inj), List.any_eq_true]
    simp only [Bool.or_eq_true, isMergeOf, isContOf, beq_iff_eq]
    exact ⟨fun ⟨h, _, h2, h3⟩ => ⟨h, h2, h3⟩, fun ⟨h, h2, h3⟩ => ⟨h, hlL h h2, h2, h3⟩⟩
  have e9 : (!none? ((factsOf g p).innerSwitch (p a) &&& at0 (factsOf g p).mergeInv (p b))) = (innermostSwitch (mkCtx g d) a).any (isMergeOf g · b) := by
    rw [Bool.eq_iff_iff, not_none?_iff (hIs.and hM H.inj), List.any_eq_true]
    simp only [isMergeOf, beq_iff_eq]
    exact ⟨fun ⟨h, _, h2, h3⟩ => ⟨h, h2, h3⟩, fun ⟨h, h2, h3⟩ => ⟨h, hsL h h2, h2, h3⟩⟩
  rw [Facts.allowedExit, Rules.allowedExit]
  dsimp only
  rw [e1, e2, e3, Bool.and_assoc, e4, e5, e6, e7, e8, e9,
    hin hLs hlL hIc hcL fun x hx => H.contSig_rep hd h1 hx, hin hIs hsL hIc hcL fun x hx => H.contSig_rep hd h1 hx,
    hin hIs hsL hLs hlL fun x hx => H.loopSig_rep hd h1 hx]

theorem exiting_iff : (factsOf g p).exiting = true ↔ ExitingTheConstruct g d (mkCtx g d) := by
  rw [Facts.exiting, H.forR hd]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have haL := mem_labels ha
  simp only [nodeOf, List.all_map, List.all_eq_true, Function.comp]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  have hbL := H.succ_mem haL hb
  rw [H.beq_eq haL hbL, H.exitEdge_eq hd h1 haL hb, H.caseFallthrough_eq hd h1 haL hbL, H.allowedExit_eq hd h1 ha hb]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro (((h | h) | h) | h) hne he
    · exact absurd h hne
    · rw [h] at he; cases he
    · exact .inl h
    · exact .inr h
  · intro h
    by_cases hne : a = b
    · exact .inl (.inl (.inl hne))
    · cases he : Rules.exitEdge g (mkCtx g d) a b with
      | false => exact .inl (.inl (.inr rfl))
      | true => exact (h hne he).elim (fun h => .inl (.inr h)) .inr

omit h1 in
/-- **The rules of the fast checker are the rules of the model.** -/
theorem verdicts_iff : ((factsOf g p).verdicts p (p g.entry)).all (·.2) = true ↔ Rules.All g d := by
  simp only [Facts.verdicts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
    have ho := H.oneBack_of hd h4
    exact ⟨(H.uniqueMerge_iff hd).mp h1, (H.headerDomMerge_iff hd).mp h2, (H.backEdgesToLoop_iff hd).mp h3, (H.oneBackEdge_iff hd).mp h4,
      (H.loopDomCont_iff hd).mp h5, (H.contDomBack_iff hd ho).mp h6, (H.backPostDomCont_iff hd ho).mp h7, (H.containsHeader_iff hd ho).mp h8,
      (H.validBreak_iff hd ho).mp h9, (H.validContinue_iff hd ho).mp h10, (H.validOuterSwitch_iff hd ho).mp h11, (H.invalidOuterSwitch_iff hd ho).mp h12,
      (H.noBranchBetweenCases_iff hd ho).mp h13, (H.branchesBetween_iff hd ho).mp h14, (H.switchDomCases_iff hd).mp h15, (H.caseOut_iff hd ho).mp h16,
      (H.caseIn_iff hd ho).mp h17, (H.switchOrder_iff hd ho).mp h18, H.entryNotTargeted_iff.mp h19, (H.loopMergeLast_iff hd).mp h20,
      (H.selMergeLast_iff hd).mp h21, (H.switchIsSel_iff hd).mp h22, (H.multipleOut_iff hd ho).mp h23, (H.exiting_iff hd ho).mp h24,
      (H.branchToCont_iff hd ho).mp h25, (H.avoidCondLoop_iff hd).mp h26⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
    have h4 := (H.oneBackEdge_iff hd).mpr h4
    have ho := H.oneBack_of hd h4
    exact ⟨(H.uniqueMerge_iff hd).mpr h1, (H.headerDomMerge_iff hd).mpr h2, (H.backEdgesToLoop_iff hd).mpr h3, h4,
      (H.loopDomCont_iff hd).mpr h5, (H.contDomBack_iff hd ho).mpr h6, (H.backPostDomCont_iff hd ho).mpr h7, (H.containsHeader_iff hd ho).mpr h8,
      (H.validBreak_iff hd ho).mpr h9, (H.validContinue_iff hd ho).mpr h10, (H.validOuterSwitch_iff hd ho).mpr h11, (H.invalidOuterSwitch_iff hd ho).mpr h12,
      (H.noBranchBetweenCases_iff hd ho).mpr h13, (H.branchesBetween_iff hd ho).mpr h14, (H.switchDomCases_iff hd).mpr h15, (H.caseOut_iff hd ho).mpr h16,
      (H.caseIn_iff hd ho).mpr h17, (H.switchOrder_iff hd ho).mpr h18, H.entryNotTargeted_iff.mpr h19, (H.loopMergeLast_iff hd).mpr h20,
      (H.selMergeLast_iff hd).mpr h21, (H.switchIsSel_iff hd).mpr h22, (H.multipleOut_iff hd ho).mpr h23, (H.exiting_iff hd ho).mpr h24,
      (H.branchToCont_iff hd ho).mpr h25, (H.avoidCondLoop_iff hd).mpr h26⟩

end Numbered

#leanspv_verify_axioms Numbered.verdicts_iff

end LeanSpv.Cfg
