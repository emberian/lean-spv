import LeanSpv.Memory.BitRel

/-!
# Executable consistency and race checker (`LeanSpv.Memory.Decide`)

The checker is synthesized from the definitions in `LeanSpv.Memory.VulkanModel` through the `RelImpl`
instances of `LeanSpv.Memory.BitRel`; there is no second copy of the model.
-/

namespace LeanSpv.Memory

open LeanSpv.Core

/-! ## The derived relations of the model

Each takes the representations it depends on as arguments, so that the checker computes every relation
once. -/

namespace Exec

variable (ex : Exec)

@[noinline] instance : RelImpl ex.size ex.inscope := by delta inscope; infer_instance
@[noinline] instance : RelImpl ex.size ex.avvisinc := by delta avvisinc; infer_instance
@[noinline] instance : RelImpl ex.size ex.posctosem := by delta posctosem; infer_instance
@[noinline] instance : RelImpl ex.size ex.posemtosc := by delta posemtosc; infer_instance
@[noinline] instance : RelImpl ex.size ex.mutordatom := by delta mutordatom; infer_instance
@[noinline] instance : RelImpl ex.size ex.selfInc := by delta selfInc; infer_instance

@[instance_reducible, noinline, nospecialize] def asmoI [RelImpl ex.size ex.mutordatom] : RelImpl ex.size ex.asmo := by delta asmo; infer_instance

@[instance_reducible, noinline, nospecialize] def rsI [RelImpl ex.size ex.asmo] : RelImpl ex.size ex.rs := by
  delta rs; infer_instance

@[instance_reducible, noinline, nospecialize] def swI [RelImpl ex.size ex.mutordatom] [RelImpl ex.size ex.inscope] [RelImpl ex.size ex.asmo] :
    RelImpl ex.size ex.sw :=
  let : RelImpl ex.size ex.rfAtom := by delta rfAtom; infer_instance
  let : RelImpl ex.size ex.rs := ex.rsI
  let : RelImpl ex.size ex.hypors := by delta hypors; infer_instance
  let : RelImpl ex.size ex.swBarrier := by delta swBarrier; infer_instance
  by delta sw; infer_instance

/-- The pairs of the release-sequence relation `rs`. -/
def bitRs : List (Nat × Nat) :=
  pairs ex.size (@rsI ex ex.asmoI).m

theorem bitRs_iff {i j : Nat} : (i, j) ∈ ex.bitRs ↔ ex.rs i j :=
  mem_pairs (@rsI ex ex.asmoI) (fun _ _ ⟨_, h, _⟩ => h.2.1.1)

/-- Its length is therefore the cardinality `#rs`. -/
theorem bitRs_nodup : ex.bitRs.Nodup := pairs_nodup _ _

/-- All sublists. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

theorem filter_mem_subs {α : Type} (p : α → Bool) (l : List α) : l.filter p ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons x xs ih =>
    rw [subs, List.mem_append]
    cases h : p x with
    | true => exact .inr (by rw [List.filter_cons_of_pos (by simp [h])]; exact List.mem_map_of_mem ih)
    | false => exact .inl (by rw [List.filter_cons_of_neg (by simp [h])]; exact ih)

/-- The storage classes that some acquire or release names. -/
def usedClasses : List SemClass := SemClass.all.filter fun c =>
  !Nat.beq (bits ex.size fun i => (ex.ev i).isSync && (ex.ev i).memSem.has c.flag) 0

/-- Enough storage-class sets to compute `ithbAny`: the non-empty sets of used classes, or any one set
when there are none. -/
def semSets : List (List SemClass) := match ex.usedClasses with
  | [] => [[.uniform]]
  | c :: cs => (subs (c :: cs)).filter fun M => !M.isEmpty

theorem ithb_congr {M M' : List SemClass} (h : ∀ c, c ∈ M ↔ c ∈ M') {i j : Nat}
    (hij : ex.ithb M i j) : ex.ithb M' i j := by
  have hSC : ex.SC M = ex.SC M' := by
    have : ∀ e : MemEvent, (M.any fun c => e.semClass? == some c) = M'.any fun c => e.semClass? == some c := by
      intro e; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, h]
    simp only [SC, this]
  have hSEM : ex.SEMSC M = ex.SEMSC M' := by
    have : ∀ e : MemEvent, (M.all fun c => e.memSem.has c.flag) = M'.all fun c => e.memSem.has c.flag := by
      intro e; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, h]
    simp only [SEMSC, this]
  unfold ithb ithbStep at *; rw [← hSC, ← hSEM]; exact hij

theorem semSets_iff (i j : Nat) :
    (∃ M, M ∈ ex.semSets ∧ ex.ithb M i j) ↔ ex.ithbAny i j := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨M, ?_, h⟩
    rintro rfl
    unfold semSets at hM
    split at hM
    · simp at hM
    · simp at hM
  · rintro ⟨M, hne, h⟩
    by_cases hsub : ∀ c ∈ M, c ∈ ex.usedClasses
    · refine ⟨ex.usedClasses.filter fun c => decide (c ∈ M), ?_, ex.ithb_congr ?_ h⟩
      · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil M hne
        have hcu := hsub c hc
        have hmem := filter_mem_subs (fun c => decide (c ∈ M)) ex.usedClasses
        have hne' : ex.usedClasses.filter (fun c => decide (c ∈ M)) ≠ [] :=
          List.ne_nil_of_mem (List.mem_filter.2 ⟨hcu, decide_eq_true hc⟩)
        unfold semSets
        split
        · next h0 => rw [h0] at hcu; cases hcu
        · next h0 =>
          rw [← h0, List.mem_filter]
          exact ⟨hmem, by simpa [List.isEmpty_iff] using hne'⟩
      · intro c; rw [List.mem_filter]; simp only [decide_eq_true_eq]
        exact ⟨fun hc => ⟨hsub c hc, hc⟩, fun hc => hc.2⟩
    · -- some class of `M` is named by no event, so only `ssw` steps remain
      have ⟨c, hcM, hcu⟩ : ∃ c, c ∈ M ∧ c ∉ ex.usedClasses := by
        simpa using hsub
      have hno : ∀ e, ¬ ex.SEMSC M e := by
        rintro e ⟨he, hs⟩
        apply hcu
        rw [Bool.and_eq_true, List.all_eq_true] at hs
        refine List.mem_filter.2 ⟨SemClass.mem_all c, ?_⟩
        have hb : (bits ex.size fun i => (ex.ev i).isSync && (ex.ev i).memSem.has c.flag).testBit e
            = true := (testBit_bits _ _ _).2 ⟨he, by simp [hs.1, hs.2 c hcM]⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro h0
        rw [Nat.eq_of_beq_eq_true h0, Nat.zero_testBit] at hb; cases hb
      obtain ⟨M', hM'⟩ : ∃ M', M' ∈ ex.semSets := by
        unfold semSets
        split
        · exact ⟨_, List.mem_singleton.2 rfl⟩
        · next c cs _ =>
          have := filter_mem_subs (fun _ => true) (c :: cs)
          rw [List.filter_eq_self.2 (by simp)] at this
          exact ⟨c :: cs, List.mem_filter.2 ⟨this, rfl⟩⟩
      refine ⟨M', hM', Rel.plus_mono ?_ i j h⟩
      rintro a b (((h | ⟨_, ⟨_, h⟩, _⟩) | h) | ⟨_, ⟨_, h⟩, _⟩)
      · exact .inl (.inl (.inl h))
      · exact absurd h (hno _)
      · obtain ⟨_, _, _, _, h⟩ := h
        exact absurd h.2.2 (hno _)
      · exact absurd h.2 (hno _)

@[instance_reducible, noinline, nospecialize] def hbI [RelImpl ex.size ex.sw] : RelImpl ex.size ex.hb :=
  let : RelImpl ex.size ex.ithbAny :=
    (RelImpl.ofFamily ex.semSets ex.ithb fun M => by delta ithb ithbStep; infer_instance).congr
      ex.semSets_iff
  by delta hb; infer_instance

@[noinline] instance {av ord : Rel} [RelImpl ex.size ex.selfInc] [RelImpl ex.size av] [RelImpl ex.size ord] :
    RelImpl ex.size (ex.waw av ord) := by delta waw; infer_instance

@[noinline] instance {av ord vis : Rel} [RelImpl ex.size ex.selfInc] [RelImpl ex.size av] [RelImpl ex.size ord]
    [RelImpl ex.size vis] : RelImpl ex.size (ex.raw av ord vis) := by delta raw; infer_instance

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
@[instance_reducible, noinline, nospecialize] def locordI [RelImpl ex.size ex.hb] [RelImpl ex.size ex.avvisinc] : RelImpl ex.size ex.locord :=
  let : RelImpl ex.size ex.selfInc := by delta selfInc; infer_instance
  let : RelImpl ex.size ex.avsg := by delta avsg; infer_instance
  let : RelImpl ex.size ex.avToWg := by delta avToWg; infer_instance
  let : RelImpl ex.size ex.avwg := by delta avwg; infer_instance
  let : RelImpl ex.size ex.avToQf := by delta avToQf; infer_instance
  let : RelImpl ex.size ex.avqf := by delta avqf; infer_instance
  let : RelImpl ex.size ex.avToSh := by delta avToSh; infer_instance
  let : RelImpl ex.size ex.avsh := by delta avsh; infer_instance
  let : RelImpl ex.size ex.vissg := by delta vissg; infer_instance
  let : RelImpl ex.size ex.visFromWg := by delta visFromWg; infer_instance
  let : RelImpl ex.size ex.viswg := by delta viswg; infer_instance
  let : RelImpl ex.size ex.visFromQf := by delta visFromQf; infer_instance
  let : RelImpl ex.size ex.visqf := by delta visqf; infer_instance
  let : RelImpl ex.size ex.visFromSh := by delta visFromSh; infer_instance
  let : RelImpl ex.size ex.vissh := by delta vissh; infer_instance
  by delta locord; infer_instance

@[instance_reducible, noinline, nospecialize] def drI [RelImpl ex.size ex.mutordatom] [RelImpl ex.size ex.locord] : RelImpl ex.size ex.dr := by
  delta dr; infer_instance

/-! ### Bytes -/

/-- Every byte some event accesses. -/
def cells : List Cell :=
  ((List.range ex.size).flatMap fun i => (List.range (ex.ev i).width).map ((ex.ev i).cell ex.layout)).eraseDups

theorem touches_mem_cells {i : Nat} {c : Cell} (h : ex.touch c i) : c ∈ ex.cells := by
  obtain ⟨hi, ht⟩ := h
  rw [touches_iff] at ht
  obtain ⟨-, h2, h3, h5, h6⟩ := ht
  rw [cells, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨c.addr - ((ex.ev i).base ex.layout).addr,
    List.mem_range.2 (by omega), ?_⟩⟩
  obtain ⟨hm, al, ad⟩ := c
  simp only at h2 h3 h5 h6
  subst h2 h3
  simp only [MemEvent.cell, Cell.mk.injEq, true_and]
  omega

/-- The relation whose acyclicity is coherence at byte `c`. -/
abbrev cohAt (c : Cell) : Rel := ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c

theorem cohAt_mem_cells {c : Cell} {i j : Nat} (h : ex.cohAt c i j) : c ∈ ex.cells := by
  rcases h with ((h | h) | ⟨((⟨_, h, _⟩ | ⟨_, h, _⟩) | h), _⟩) | h
  · exact ex.touches_mem_cells h.2.1
  · have := h.2.2; simp only [Bool.and_eq_true] at this
    exact ex.touches_mem_cells ⟨h.2.1, this.1.2⟩
  · have := h.2.2; simp only [Bool.and_eq_true] at this
    exact ex.touches_mem_cells ⟨h.2.1, this.1.2⟩
  · have := h.2.2; simp only [Bool.and_eq_true] at this
    exact ex.touches_mem_cells ⟨h.2.1, this.1.2⟩
  · exact ex.touches_mem_cells h.2.2
  · exact ex.touches_mem_cells h.2.1

@[noinline, nospecialize] def decCoherence [RelImpl ex.size ex.locord] [RelImpl ex.size ex.asmo] :
    Decidable (∀ c, Rel.Acyclic (ex.cohAt c)) :=
  let (c : Cell) : Decidable (Rel.Acyclic (ex.cohAt c)) :=
    let : RelImpl ex.size (ex.at_ ex.locord c) := by delta at_; infer_instance
    let : RelImpl ex.size (ex.at_ ex.asmo c) := by delta at_; infer_instance
    let : RelImpl ex.size (ex.frAt c) := by delta frAt; infer_instance
    decAcyclic ex.size _
  decidable_of_iff (∀ c ∈ ex.cells, Rel.Acyclic (ex.cohAt c)) (by
    refine ⟨fun h c i hi => ?_, fun h c _ => h c⟩
    have : ∃ j, ex.cohAt c i j := by
      clear h; generalize hx : i = x at hi
      have : ∀ {a b}, ((ex.cohAt c) ⁺ʳ) a b → ∃ j, ex.cohAt c a j := by
        intro a b hab
        induction hab with
        | single h => exact ⟨_, h⟩
        | tail _ _ ih => exact ih
      subst hx; exact this hi
    obtain ⟨j, hj⟩ := this
    exact h c (ex.cohAt_mem_cells hj) i hi)

/-- A non-atomic read at byte `c` of a write that a later write shadows. -/
abbrev shadowAt (c : Cell) : Rel :=
  (ex.rfAt c ⨾ ⟦ex.R \ ex.A⟧) ∩ Rel.twoplus (⟦ex.W⟧ ⨾ ex.at_ ex.locord c)

@[noinline, nospecialize] def decShadow [RelImpl ex.size ex.locord] : Decidable (∀ c, Rel.Empty (ex.shadowAt c)) :=
  let (c : Cell) : Decidable (Rel.Empty (ex.shadowAt c)) :=
    let : RelImpl ex.size (ex.at_ ex.locord c) := by delta at_; infer_instance
    decEmpty ex.size _
  decidable_of_iff (∀ c ∈ ex.cells, Rel.Empty (ex.shadowAt c)) (by
    refine ⟨fun h c i j hij => ?_, fun h c _ => h c⟩
    have hc : c ∈ ex.cells := by
      obtain ⟨⟨k, h1, _⟩, _⟩ := hij
      have := h1.2.2; simp only [Bool.and_eq_true] at this
      exact ex.touches_mem_cells ⟨h1.2.1, this.1.2⟩
    exact h c hc i j hij)

/-! ### Well-formedness -/

/-- `WellFormed` as a conjunction, cheapest checks first. -/
def WellFormedAll : Prop :=
  (∀ i, i < ex.size → (ex.ev i).eid = i)
  ∧ (∀ i, i < ex.size → semanticsOk (ex.ev i) = true)
  ∧ (∀ i, i < ex.size → accessOk (ex.ev i) = true)
  ∧ ex.rf.length = ex.size
  ∧ (∀ r, r < ex.size → (ex.rf.getD r []).length = (ex.ev r).readWidth)
  ∧ (∀ r, r < ex.size → ∀ k, k < (ex.ev r).readWidth → ex.srcOk r k (ex.src r k) = true)
  ∧ ex.co.Nodup ∧ (∀ w ∈ ex.co, ex.W w)
  ∧ (∀ w, w < ex.size → (ex.ev w).isW = true → w ∈ ex.co)
  ∧ Rel.Empty ((ex.sthd \ Rel.id) \ Rel.rai ex.po)
  ∧ Rel.Empty (ex.scbarinst ∩ Rel.rai ex.po)
  ∧ Rel.Empty ((ex.po ⨾ ex.scbarinst ⨾ ex.po) ∩ ex.scbarinst)
  ∧ (∀ s ∈ [Scope.device, .queueFamily, .workgroup, .subgroup],
      Rel.Empty (ex.scbarinst ⨾ ⟦ex.SCOPE s⟧ \ (ex.SCOPE s ×ˢ ex.SCOPE s)))
  ∧ Rel.Empty (ex.scbarinst ⨾ ⟦ex.ACQ⟧ \ (ex.ACQ ×ˢ ex.ACQ))
  ∧ Rel.Empty (ex.scbarinst ⨾ ⟦ex.REL⟧ \ (ex.REL ×ˢ ex.REL))
  ∧ (∀ c ∈ SemClass.all,
      Rel.Empty (ex.scbarinst ⨾ ⟦ex.SEMSC [c]⟧ \ (ex.SEMSC [c] ×ˢ ex.SEMSC [c])))
  ∧ Rel.Empty ((ex.asmo ⨾ ex.asmo) \ ex.asmo)

theorem wellFormedAll_iff : ex.WellFormedAll ↔ ex.WellFormed :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩ =>
    ⟨a, j, b, c, k, l, m, n, o, p, d, e, f, g, h, i, q⟩,
   fun ⟨a, j, b, c, k, l, m, n, o, p, d, e, f, g, h, i, q⟩ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
@[noinline, nospecialize] def decWellFormed [RelImpl ex.size ex.asmo] : Decidable ex.WellFormed :=
  let d1 := decEmpty ex.size ((ex.sthd \ Rel.id) \ Rel.rai ex.po)
  let d2 := decEmpty ex.size (ex.scbarinst ∩ Rel.rai ex.po)
  let d3 := decEmpty ex.size ((ex.po ⨾ ex.scbarinst ⨾ ex.po) ∩ ex.scbarinst)
  let d4 (s : Scope) := decEmpty ex.size (ex.scbarinst ⨾ ⟦ex.SCOPE s⟧ \ (ex.SCOPE s ×ˢ ex.SCOPE s))
  let d5 := decEmpty ex.size (ex.scbarinst ⨾ ⟦ex.ACQ⟧ \ (ex.ACQ ×ˢ ex.ACQ))
  let d6 := decEmpty ex.size (ex.scbarinst ⨾ ⟦ex.REL⟧ \ (ex.REL ×ˢ ex.REL))
  let d7 (c : SemClass) :=
    decEmpty ex.size (ex.scbarinst ⨾ ⟦ex.SEMSC [c]⟧ \ (ex.SEMSC [c] ×ˢ ex.SEMSC [c]))
  let d8 := decEmpty ex.size ((ex.asmo ⨾ ex.asmo) \ ex.asmo)
  let d9 : Decidable (∀ w ∈ ex.co, ex.W w) :=
    inferInstanceAs (Decidable (∀ w ∈ ex.co, w < ex.size ∧ (ex.ev w).isW = true))
  let : Decidable ex.WellFormedAll := by delta WellFormedAll; infer_instance
  decidable_of_iff _ ex.wellFormedAll_iff

/-- `VulkanConsistent.singleCopy` at one byte. -/
def singleCopyOk (r : Nat) (row : List (Option Nat)) (k : Nat) : Bool := match row.getD k none with
  | none => true
  | some w => !((ex.ev w).isA && (ex.ev w).sameFootprint ex.layout (ex.ev r))
      || (List.range (ex.ev r).width).all fun k' => row.getD k' none == some w

theorem singleCopyOk_iff (r k : Nat) : ex.singleCopyOk r (ex.rf.getD r []) k = true ↔ ∀ w, ex.src r k = some w →
    (ex.ev w).isA = true → (ex.ev w).sameFootprint ex.layout (ex.ev r) = true →
    ∀ k', k' < (ex.ev r).width → ex.src r k' = some w := by
  unfold singleCopyOk src
  cases (ex.rf.getD r []).getD k none with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, forall_eq', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      List.all_eq_true, List.mem_range, beq_iff_eq]
    cases (ex.ev w).isA <;> cases (ex.ev w).sameFootprint ex.layout (ex.ev r) <;> simp

/-- `VulkanConsistent.singleCopy` for the read `r`, whose bytes have the sources `row`. -/
def rowCopyOk (r : Nat) (row : List (Option Nat)) : Bool :=
  !((ex.ev r).isR && (ex.ev r).isA)
    || (List.range (ex.ev r).width).all fun k => ex.singleCopyOk r row k

/-- `VulkanConsistent.singleCopy` as nested loops. -/
def singleCopyAll : Bool := (List.range ex.size).all fun r => ex.rowCopyOk r (ex.rf.getD r [])

theorem consistent_iff_parts :
    (ex.WellFormed ∧ (∀ c, Rel.Acyclic (ex.cohAt c)) ∧ (∀ c, Rel.Empty (ex.shadowAt c))
      ∧ ex.singleCopyAll = true) ↔ VulkanConsistent ex := by
  have key : ex.singleCopyAll = true ↔ ∀ r, r < ex.size → (ex.ev r).isR = true → (ex.ev r).isA = true →
      ∀ k, k < (ex.ev r).width → ex.singleCopyOk r (ex.rf.getD r []) k = true := by
    simp only [singleCopyAll, rowCopyOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff]
    constructor
    · intro h r hr h1 h2
      rcases h r hr with (h3 | h3) | h3
      · rw [h1] at h3; cases h3
      · rw [h2] at h3; cases h3
      · exact h3
    · intro h r hr
      cases h1 : (ex.ev r).isR <;> cases h2 : (ex.ev r).isA <;> simp
      exact h r hr h1 h2
  rw [key]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun r hr ha k hk =>
      (ex.singleCopyOk_iff r k).1 (d r hr.1 hr.2 ha.2 k hk)⟩,
    fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun r hr hR hA k hk =>
      (ex.singleCopyOk_iff r k).2 (d r ⟨hr, hR⟩ ⟨hr, hA⟩ k hk)⟩⟩

@[noinline, nospecialize] def decConsistent [RelImpl ex.size ex.asmo] [RelImpl ex.size ex.locord] :
    Decidable (VulkanConsistent ex) :=
  let _d1 := ex.decWellFormed
  let _d2 := ex.decCoherence
  let _d3 := ex.decShadow
  decidable_of_iff _ ex.consistent_iff_parts

@[noinline, nospecialize] def decRaceFree [RelImpl ex.size ex.mutordatom] [RelImpl ex.size ex.locord] :
    Decidable (VulkanRaceFree ex) :=
  let _d := ex.drI
  decEmpty ex.size ex.dr

/-- The derived relations that the verdicts need, each computed once. -/
structure Derived where
  mutordatom : RelImpl ex.size ex.mutordatom
  asmo : RelImpl ex.size ex.asmo
  locord : RelImpl ex.size ex.locord

@[noinline, nospecialize] def derived : Derived ex :=
  let _i1 : RelImpl ex.size ex.mutordatom := inferInstance
  let _i2 : RelImpl ex.size ex.asmo := ex.asmoI
  let _i3 : RelImpl ex.size ex.sw := ex.swI
  let _i4 : RelImpl ex.size ex.hb := ex.hbI
  ⟨inferInstance, inferInstance, ex.locordI⟩

/-- Is the execution consistent, and is it race-free? -/
@[noinline, nospecialize] def verdictsOf (d : Derived ex) : Bool × Bool :=
  (@decide _ (@decConsistent ex d.asmo d.locord), @decide _ (@decRaceFree ex d.mutordatom d.locord))

@[inherit_doc verdictsOf] def verdicts : Bool × Bool := ex.verdictsOf ex.derived

end Exec

/-! ## The checker -/

/-- Is the candidate execution consistent? -/
def checkConsistent (ex : Exec) : Bool := ex.verdicts.1

/-- Is the candidate execution consistent and free of data races? -/
def checkVulkanExec (ex : Exec) : Bool :=
  let v := ex.verdicts
  v.1 && v.2

theorem checkConsistent_iff (ex : Exec) : checkConsistent ex = true ↔ VulkanConsistent ex :=
  @decide_eq_true_iff _ (_)

theorem checkVulkanExec_iff (ex : Exec) :
    checkVulkanExec ex = true ↔ VulkanConsistent ex ∧ VulkanRaceFree ex := by
  rw [checkVulkanExec, Bool.and_eq_true]
  exact and_congr (@decide_eq_true_iff _ (_)) (@decide_eq_true_iff _ (_))

instance (ex : Exec) : Decidable (VulkanConsistent ex) := decidable_of_iff _ (checkConsistent_iff ex)
instance (ex : Exec) : Decidable (VulkanRaceFree ex) :=
  decidable_of_iff (ex.verdicts.2 = true) (@decide_eq_true_iff _ (_))
instance (ex : Exec) : Decidable (HasDataRace ex) :=
  decidable_of_iff (ex.verdicts.2 = false) (by
    rw [← Classical.not_not (a := HasDataRace ex), ← raceFree_iff_not_hasDataRace, ← Bool.not_eq_true]
    exact not_congr (@decide_eq_true_iff _ (_)))

/-! ## Exhaustive search over witnesses

A litmus test fixes the events (hence the values read) and asks whether *some* `rf` and `co` make the
execution consistent. -/

/-- One choice from every list. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (choices ls).map (x :: ·)

theorem mem_choices {α : Type} (d : α) (ls : List (List α)) (xs : List α) (hlen : xs.length = ls.length)
    (h : ∀ i, i < ls.length → xs.getD i d ∈ ls.getD i []) : xs ∈ choices ls := by
  induction ls generalizing xs with
  | nil => simp [choices, List.length_eq_zero_iff.1 hlen]
  | cons l ls ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      rw [choices, List.mem_flatMap]
      refine ⟨x, by simpa using h 0 (by simp), List.mem_map_of_mem (ih xs (by simpa using hlen) ?_)⟩
      intro i hi
      simpa using h (i + 1) (by simpa using hi)

/-- `x` inserted at every position. -/
def inserts {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)

/-- All permutations. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (inserts x)

theorem mem_inserts {α : Type} (x : α) (as bs : List α) : as ++ x :: bs ∈ inserts x (as ++ bs) := by
  induction as with
  | nil => cases bs <;> simp [inserts]
  | cons a as ih => simp only [List.cons_append, inserts]; exact .tail _ (List.mem_map_of_mem ih)

theorem mem_perms {α : Type} : ∀ (l l' : List α), l'.Perm l → l' ∈ perms l
  | [], l', h => by simp [perms, h.eq_nil]
  | x :: xs, l', h => by
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem (h.symm.subset (List.mem_cons_self ..))
    have : (as ++ bs).Perm xs := (List.perm_middle.symm.trans h).cons_inv
    exact List.mem_flatMap.2 ⟨as ++ bs, mem_perms xs _ this, mem_inserts x as bs⟩

namespace Exec

variable (ex : Exec)

/-- The execution with another witness. -/
def withWitness (rf : List (List (Option Nat))) (co : List Nat) : Exec := { ex with rf := rf, co := co }

/-- The legal sources of byte `k` of read `r`. -/
def srcChoices (r k : Nat) : List (Option Nat) :=
  (none :: (List.range ex.size).map some).filter (ex.srcOk r k)

/-- The sources of all bytes of read `r`, torn only where single-copy atomicity allows it. -/
def rowChoices (r : Nat) : List (List (Option Nat)) :=
  (choices ((List.range (ex.ev r).readWidth).map (ex.srcChoices r))).filter (ex.rowCopyOk r)

/-- All `rf` with a legal source for every byte. -/
def rfChoices : List (List (List (Option Nat))) :=
  choices ((List.range ex.size).map ex.rowChoices)

/-- All coherence orders. -/
def coChoices : List (List Nat) := perms ((List.range ex.size).filter fun i => (ex.ev i).isW)

/-- `φ` holds of every candidate witness. -/
def checkAll (φ : Exec → Bool) : Bool :=
  ex.rfChoices.all fun rf => ex.coChoices.all fun co => φ (ex.withWitness rf co)

/-- The search is exhaustive: `φ` holds of every consistent execution with these events. -/
theorem checkAll_sound {φ : Exec → Bool} (h : ex.checkAll φ = true) (rf : List (List (Option Nat)))
    (co : List Nat) (hc : VulkanConsistent (ex.withWitness rf co)) : φ (ex.withWitness rf co) = true := by
  have hwf := hc.wf
  have hrf : rf ∈ ex.rfChoices := by
    refine mem_choices [] _ _ (by rw [List.length_map, List.length_range]; exact hwf.rfSize) ?_
    intro r hr
    simp only [List.length_map, List.length_range] at hr
    have h1 : (rf.getD r []).length = (ex.ev r).readWidth := hwf.rfRow r hr
    have h2 : ((List.range ex.size).map ex.rowChoices).getD r [] = ex.rowChoices r := by
      simp [List.getD, hr]
    rw [h2]
    have hcopy : ex.rowCopyOk r (rf.getD r []) = true :=
      List.all_eq_true.1 ((ex.withWitness rf co).consistent_iff_parts.2 hc).2.2.2 r (List.mem_range.2 hr)
    refine List.mem_filter.2 ⟨?_, hcopy⟩
    refine mem_choices none _ _ (by simpa using h1) ?_
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    have h3 : ((List.range (ex.ev r).readWidth).map (ex.srcChoices r)).getD k [] = ex.srcChoices r k := by
      simp [List.getD, hk]
    rw [h3]
    have h4 : ex.srcOk r k ((rf.getD r []).getD k none) = true := hwf.rfSource r hr k hk
    refine List.mem_filter.2 ⟨?_, h4⟩
    cases hs : (rf.getD r []).getD k none with
    | none => exact .head _
    | some w =>
      rw [hs] at h4
      simp only [srcOk, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h4
      exact .tail _ (List.mem_map_of_mem (List.mem_range.2 h4.1.1.1.1))
  have hco : co ∈ ex.coChoices := by
    refine mem_perms _ _ ((List.perm_ext_iff_of_nodup hwf.coNodup
      (List.nodup_range.sublist List.filter_sublist)).2 fun w => ?_)
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun hw => hwf.coWrites w hw, fun hw => hwf.coTotal w hw.1 hw.2⟩
  exact List.all_eq_true.1 (List.all_eq_true.1 h rf hrf) co hco

/-- No witness makes the execution consistent. -/
def checkForbidden : Bool := ex.checkAll fun e => !checkConsistent e

theorem checkForbidden_sound (h : ex.checkForbidden = true) (rf : List (List (Option Nat)))
    (co : List Nat) : ¬ VulkanConsistent (ex.withWitness rf co) := by
  intro hc
  have := ex.checkAll_sound h rf co hc
  rw [(checkConsistent_iff _).2 hc] at this
  cases this

end Exec

#leanspv_verify_axioms Exec.bitRs_iff
#leanspv_verify_axioms checkConsistent_iff
#leanspv_verify_axioms checkVulkanExec_iff
#leanspv_verify_axioms Exec.checkAll_sound
#leanspv_verify_axioms Exec.checkForbidden_sound

end LeanSpv.Memory
