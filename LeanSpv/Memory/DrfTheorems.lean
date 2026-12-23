import LeanSpv.Memory.VulkanModel

/-!
# Data-race freedom and barrier confluence (`LeanSpv.Memory.DrfTheorems`)

General theorems about the model, for any number of threads, events and bytes:

* `controlBarrier_synchronizes_workgroup`: a workgroup control barrier with acquire-release semantics
  orders the accesses before it in one thread before the accesses after it in another;
* `controlBarrier_noRace`: with availability and visibility, they are also race-free;
* `barrier_epoch_unique_read_value`: a read in a later barrier epoch returns the last value written;
* `disjoint_footprint_epoch_raceFree`: disjoint footprints per epoch give race freedom;
* `aliased_read_races`, `deviceDomain_noRace`: a write read through another reference races unless the
  device domain orders them;
* `atomic_rmw_chain_total_unique`: concurrent atomic read-modify-writes form one chain, so an
  `atomicAdd` counter hands out every ticket once;
* `coherence_iff_eventLevel`: on uniform footprints the byte-level coherence axiom is that of
  `spirv.als`.

Happens-before alone does not exclude a race on a write: `spirv.als` also requires the write to be made
available, and made visible to a later read. The theorems about races therefore ask for `MakeAvailable`
and `MakeVisible`, on the barrier or on the access (`coherent` in GLSL).
-/

namespace LeanSpv.Memory

open LeanSpv.Core

namespace Exec

variable {ex : Exec}

/-! ## Elementary facts -/

theorem sthd_iff {i j : Nat} :
    ex.sthd i j ↔ i < ex.size ∧ j < ex.size ∧ (ex.ev i).thread = (ex.ev j).thread := by
  simp [sthd, prel]

theorem po_iff {i j : Nat} : ex.po i j ↔
    i < ex.size ∧ j < ex.size ∧ (ex.ev i).thread = (ex.ev j).thread
      ∧ (ex.ev i).poIndex < (ex.ev j).poIndex := by
  simp [po, prel, Nat.blt, Nat.succ_le_iff]

theorem swg_iff {i j : Nat} : ex.swg i j ↔ i < ex.size ∧ j < ex.size
    ∧ (ex.ev i).thread.inSameScope (ex.ev j).thread .workgroup := by
  simp [swg, sameScope, prel, sameInstance_iff]

theorem po_sthd {i j : Nat} (h : ex.po i j) : ex.sthd i j := by
  rw [po_iff] at h; rw [sthd_iff]; exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem sthd_symm {i j : Nat} (h : ex.sthd i j) : ex.sthd j i := by
  rw [sthd_iff] at *; exact ⟨h.2.1, h.1, h.2.2.symm⟩

theorem sthd_trans {i j k : Nat} (h : ex.sthd i j) (h' : ex.sthd j k) : ex.sthd i k := by
  rw [sthd_iff] at *; exact ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem swg_symm {i j : Nat} (h : ex.swg i j) : ex.swg j i := by
  rw [swg_iff] at *; exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

theorem swg_trans {i j k : Nat} (h : ex.swg i j) (h' : ex.swg j k) : ex.swg i k := by
  rw [swg_iff] at *
  exact ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem sthd_swg {i j : Nat} (h : ex.sthd i j) : ex.swg i j := by
  rw [sthd_iff] at h; rw [swg_iff]
  exact ⟨h.1, h.2.1, by rw [h.2.2], by rw [h.2.2]⟩

/-- Program order is total on the events of a thread. -/
theorem po_total (h : ex.WellFormed) {i j : Nat} (hs : ex.sthd i j) (hij : i ≠ j) :
    ex.po i j ∨ ex.po j i :=
  Classical.byContradiction fun hn => h.poTotal i j ⟨⟨hs, hij⟩, hn⟩

theorem po_hb {i j : Nat} (h : ex.po i j) : ex.hb i j := .inr h

theorem ithb_hb {M : List SemClass} (hM : M ≠ []) {i j : Nat} (h : ex.ithb M i j) : ex.hb i j :=
  .inl ⟨M, hM, h⟩

theorem isAccess_of_isR {e : MemEvent} (h : e.isR = true) : e.isAccess = true := by
  simp [MemEvent.isAccess, h]

theorem isAccess_of_isW {e : MemEvent} (h : e.isW = true) : e.isAccess = true := by
  simp [MemEvent.isAccess, h]

theorem access_not_cbar {e : MemEvent} (h : e.isAccess = true) : e.isCBAR = false := by
  unfold MemEvent.isAccess MemEvent.isR MemEvent.isW at h
  unfold MemEvent.isCBAR
  cases hk : e.kind <;> simp_all

/-! ## Control barriers -/

/-- `b` is `OpControlBarrier(Workgroup, Workgroup, AcquireRelease | c | …)`: execution scope and memory
scope are the workgroup, and the semantics are acquire and release and cover storage class `c`. -/
structure FullBarrier (ex : Exec) (c : SemClass) (b : Nat) : Prop where
  lt : b < ex.size
  kind : ∃ d, (ex.ev b).kind = .controlBarrier d .workgroup
  scope : (ex.ev b).memScope = .workgroup
  acq : (ex.ev b).memSem.hasAcq = true
  rel : (ex.ev b).memSem.hasRel = true
  covers : (ex.ev b).memSem.has c.flag = true

namespace FullBarrier

variable {c : SemClass} {b : Nat}

theorem isCBAR (h : FullBarrier ex c b) : ex.CBAR b := by
  obtain ⟨d, hd⟩ := h.kind; exact ⟨h.lt, by simp [MemEvent.isCBAR, hd]⟩

theorem isF (h : FullBarrier ex c b) : ex.F b := by
  obtain ⟨d, hd⟩ := h.kind; exact ⟨h.lt, by simp [MemEvent.isF, MemEvent.isBarrier, hd, h.acq]⟩

theorem isACQ (h : FullBarrier ex c b) : ex.ACQ b := by
  have hF : (ex.ev b).isF = true := h.isF.2
  exact ⟨h.lt, by simp [MemEvent.isACQ, hF, h.acq]⟩

theorem isREL (h : FullBarrier ex c b) : ex.REL b := by
  have hF : (ex.ev b).isF = true := h.isF.2
  exact ⟨h.lt, by simp [MemEvent.isREL, hF, h.rel]⟩

theorem isSEMSC (h : FullBarrier ex c b) : ex.SEMSC [c] b := by
  have hA : (ex.ev b).isACQ = true := h.isACQ.2
  exact ⟨h.lt, by simp [MemEvent.isSync, hA, h.covers]⟩

theorem scopeWg (h : FullBarrier ex c b) : ex.SCOPEge_WG b := .inr ⟨h.lt, by simp [h.scope]⟩

/-- The operands `Workgroup, Workgroup, AcquireRelease | c`. -/
theorem of_operands {d : Nat} (hlt : b < ex.size)
    (hk : (ex.ev b).kind = .controlBarrier d .workgroup) (hm : (ex.ev b).memScope = .workgroup)
    (hs : (ex.ev b).memSem = ⟨MemSemMask.acquireRelease.bits ||| c.flag.bits⟩) : FullBarrier ex c b := by
  refine ⟨hlt, ⟨d, hk⟩, hm, ?_, ?_, ?_⟩ <;> rw [hs] <;> cases c <;> decide

end FullBarrier

/-- Two participants of one dynamic workgroup barrier synchronize. -/
theorem barrier_sw {c : SemClass} {b₁ b₂ : Nat} (h₁ : FullBarrier ex c b₁) (h₂ : FullBarrier ex c b₂)
    (hinst : ex.scbarinst b₁ b₂) (hne : b₁ ≠ b₂) : ex.sw b₁ b₂ := by
  have hwg : ex.swg b₁ b₂ := by
    refine ⟨h₁.lt, h₂.lt, ?_⟩
    obtain ⟨d, hd⟩ := h₁.kind
    obtain ⟨d', hd'⟩ := h₂.kind
    have := hinst.2.2
    simp only [sameBarrier, cbarKey, hd, hd', Bool.and_eq_true] at this
    exact this.2
  have hin : ex.inscope b₁ b₂ := .inl (.inr ⟨hwg, h₁.scopeWg, h₂.scopeWg⟩)
  refine ⟨hin, .inr ?_⟩
  refine ⟨b₁, ⟨rfl, h₁.isREL, h₁.isF⟩, b₁, .inr rfl, b₁, ⟨rfl, h₁.isCBAR⟩, b₂, ⟨⟨hinst, hin⟩, hne⟩,
    b₂, ⟨rfl, h₂.isCBAR⟩, b₂, .inr rfl, rfl, h₂.isACQ, h₂.isF⟩

theorem barrier_ithb {c : SemClass} {b₁ b₂ : Nat} (h₁ : FullBarrier ex c b₁) (h₂ : FullBarrier ex c b₂)
    (hinst : ex.scbarinst b₁ b₂) (hne : b₁ ≠ b₂) : ex.ithb [c] b₁ b₂ := by
  refine .single (.inl (.inl (.inr ?_)))
  rw [Rel.stor_comp, Rel.comp_stor]
  exact ⟨h₁.isSEMSC, barrier_sw h₁ h₂ hinst hne, h₂.isSEMSC⟩

theorem before_barrier_ithb {c : SemClass} {e b : Nat} (hb : FullBarrier ex c b) (he : ex.SC [c] e)
    (hpo : ex.po e b) : ex.ithb [c] e b := by
  refine .single (.inl (.inr ?_))
  rw [Rel.stor_comp, Rel.comp_stor]
  exact ⟨.inl he, hpo, hb.isREL, hb.isSEMSC⟩

theorem after_barrier_ithb {c : SemClass} {b e : Nat} (hb : FullBarrier ex c b) (he : ex.SC [c] e)
    (hpo : ex.po b e) : ex.ithb [c] b e := by
  refine .single (.inr ?_)
  rw [Rel.stor_comp, Rel.comp_stor]
  exact ⟨⟨hb.isACQ, hb.isSEMSC⟩, hpo, .inl he⟩

/-- `e₁` is before, and `e₂` after, the same dynamic workgroup barrier, in different threads. -/
structure AcrossBarrier (ex : Exec) (c : SemClass) (e₁ b₁ b₂ e₂ : Nat) : Prop where
  first : FullBarrier ex c b₁
  second : FullBarrier ex c b₂
  inst : ex.scbarinst b₁ b₂
  before : ex.po e₁ b₁
  after : ex.po b₂ e₂
  thread : (ex.ev e₁).thread ≠ (ex.ev e₂).thread

namespace AcrossBarrier

variable {c : SemClass} {e₁ b₁ b₂ e₂ : Nat}

theorem ne (h : AcrossBarrier ex c e₁ b₁ b₂ e₂) : b₁ ≠ b₂ := by
  rintro rfl
  have h1 := po_iff.1 h.before
  have h2 := po_iff.1 h.after
  exact h.thread (h1.2.2.1.trans h2.2.2.1)

theorem hb_barriers (h : AcrossBarrier ex c e₁ b₁ b₂ e₂) : ex.hb b₁ b₂ :=
  ithb_hb (by simp) (barrier_ithb h.first h.second h.inst h.ne)

theorem hb_from (h : AcrossBarrier ex c e₁ b₁ b₂ e₂) (h₂ : ex.SC [c] e₂) : ex.hb b₁ e₂ :=
  ithb_hb (by simp) (Rel.plus_trans (barrier_ithb h.first h.second h.inst h.ne)
    (after_barrier_ithb h.second h₂ h.after))

theorem hb_to (h : AcrossBarrier ex c e₁ b₁ b₂ e₂) (h₁ : ex.SC [c] e₁) : ex.hb e₁ b₂ :=
  ithb_hb (by simp) (Rel.plus_trans (before_barrier_ithb h.first h₁ h.before)
    (barrier_ithb h.first h.second h.inst h.ne))

theorem swg_barriers (h : AcrossBarrier ex c e₁ b₁ b₂ e₂) : ex.swg b₁ b₂ := by
  refine ⟨h.first.lt, h.second.lt, ?_⟩
  obtain ⟨d, hd⟩ := h.first.kind
  obtain ⟨d', hd'⟩ := h.second.kind
  have := h.inst.2.2
  simp only [sameBarrier, cbarKey, hd, hd', Bool.and_eq_true] at this
  exact this.2

end AcrossBarrier

/-- **Control barriers synchronize a workgroup.** An access before an
`OpControlBarrier(Workgroup, Workgroup, AcquireRelease | c)` in one thread happens before every access
after the same dynamic barrier in another thread, when the barrier's semantics cover their storage
class. -/
theorem controlBarrier_synchronizes_workgroup {c : SemClass} {e₁ b₁ b₂ e₂ : Nat}
    (h : AcrossBarrier ex c e₁ b₁ b₂ e₂) (h₁ : ex.SC [c] e₁) (h₂ : ex.SC [c] e₂) : ex.hb e₁ e₂ :=
  ithb_hb (by simp) (Rel.plus_trans (before_barrier_ithb h.first h₁ h.before)
    (Rel.plus_trans (barrier_ithb h.first h.second h.inst h.ne)
      (after_barrier_ithb h.second h₂ h.after)))

/-! ## Availability and visibility across a barrier -/

/-- The write `w` is made available to the workgroup by itself (`MakePointerAvailable`, or atomic) or by
the later barrier `b` (`MakeAvailable`). -/
def MadeAvailable (ex : Exec) (w b : Nat) : Prop := ex.AVWG w ∨ ex.SEMAV b

/-- The read `r` is made visible from the workgroup by itself or by the earlier barrier `b`. -/
def MadeVisible (ex : Exec) (r b : Nat) : Prop := ex.VISWG r ∨ ex.SEMVIS b

theorem chained_refl {r : Rel} {i : Nat} (h : r i i) : ex.chained r i i := by
  unfold chained; split
  · exact h
  · exact ⟨h, rfl⟩

theorem avwg_refl {i : Nat} (h : ex.AVWG i) : ex.avwg i i :=
  ⟨i, chained_refl (.inr rfl), rfl, h⟩

theorem viswg_refl {i : Nat} (h : ex.VISWG i) : ex.viswg i i :=
  ⟨i, ⟨rfl, h⟩, chained_refl (.inr rfl)⟩

theorem sref_symm {i j : Nat} (h : ex.sref i j) : ex.sref j i := by
  simp only [sref, prel, Bool.and_eq_true, Nat.beq_eq] at *
  exact ⟨h.2.1, h.1, ⟨⟨h.2.2.1.1.2, h.2.2.1.1.1⟩, by rw [beq_iff_eq] at *; exact h.2.2.1.2.symm⟩,
    h.2.2.2.symm⟩

theorem sref_refl {i : Nat} (h : ex.RW i) : ex.sref i i := by
  have h2 : (ex.ev i).isAccess = true := h.2
  exact ⟨h.1, h.1, by simp [h2]⟩

theorem sloc_rw {i j : Nat} (h : ex.sloc i j) : ex.RW i ∧ ex.RW j := by
  obtain ⟨c, h1, h2⟩ := sloc_iff.1 h
  exact ⟨⟨h1.1, (touches_iff.1 h1.2).1⟩, h2.1, (touches_iff.1 h2.2).1⟩

theorem sloc_refl {i j : Nat} (h : ex.sloc i j) : ex.sloc i i := by
  obtain ⟨c, h1, _⟩ := sloc_iff.1 h; exact sloc_iff.2 ⟨c, h1, h1⟩

/-- An access with its own availability or visibility operation includes itself. -/
theorem selfInc_refl {i j : Nat} (hs : ex.sloc i j) (h : ex.AV i ∨ ex.VIS i) : ex.selfInc i i := by
  refine ⟨.inr rfl, .inr (.inl ?_)⟩
  rw [Rel.stor_comp]
  exact ⟨h, sref_refl (sloc_rw hs).1, sloc_refl hs⟩

theorem selfInc_av {c : SemClass} {w b : Nat} (hb : FullBarrier ex c b) (hw : ex.SC [c] w)
    (hpo : ex.po w b) (hav : ex.SEMAV b) : ex.selfInc w b := by
  have hrw : ex.RW w := ⟨hw.1, by have := hw.2; rw [Bool.and_eq_true] at this; exact this.1⟩
  exact ⟨.inl hpo, .inl (.inl (.inr ⟨scToSem_iff.2 ⟨c, hw, hb.isSEMSC⟩, hrw, hav⟩))⟩

theorem selfInc_vis {c : SemClass} {b r : Nat} (hb : FullBarrier ex c b) (hr : ex.SC [c] r)
    (hpo : ex.po b r) (hvis : ex.SEMVIS b) : ex.selfInc b r := by
  have hrw : ex.RW r := ⟨hr.1, by have := hr.2; rw [Bool.and_eq_true] at this; exact this.1⟩
  exact ⟨.inl hpo, .inl (.inr ⟨scToSem_iff.2 ⟨c, hr, hb.isSEMSC⟩, hvis, hrw⟩)⟩

theorem locord_read {r e : Nat} (hs : ex.sloc r e) (hr : ex.R r) (hnr : ex.NONPRIV r)
    (hne : ex.NONPRIV e) (h : ex.hb r e) : ex.locord r e := by
  refine ⟨hs, .inl (.inl (.inl (.inl (.inr ?_))))⟩
  rw [Rel.stor_comp, Rel.comp_stor]
  exact ⟨⟨hr, hnr⟩, h, (sloc_rw hs).2, hne⟩

theorem locord_sameThread {i j : Nat} (hs : ex.sloc i j) (hr : ex.sref i j) (h : ex.po i j) :
    ex.locord i j :=
  ⟨hs, .inl (.inl (.inl (.inl (.inl ⟨⟨po_hb h, po_sthd h⟩, hr⟩))))⟩

/-- **Accesses on either side of a workgroup barrier are location-ordered.** A write must be made
available, and also visible if the later access reads. -/
theorem controlBarrier_locord {c : SemClass} {e₁ b₁ b₂ e₂ : Nat} (h : AcrossBarrier ex c e₁ b₁ b₂ e₂)
    (h₁ : ex.SC [c] e₁) (h₂ : ex.SC [c] e₂) (hn₁ : ex.NONPRIV e₁) (hn₂ : ex.NONPRIV e₂)
    (hs : ex.sloc e₁ e₂) (hr : ex.sref e₁ e₂)
    (hav : ex.W e₁ → MadeAvailable ex e₁ b₁) (hvis : ex.R e₂ → MadeVisible ex e₂ b₂) :
    ex.locord e₁ e₂ := by
  have hb := controlBarrier_synchronizes_workgroup h h₁ h₂
  have hwg₁ : ex.swg e₁ b₁ := sthd_swg (po_sthd h.before)
  have hwg₂ : ex.swg b₂ e₂ := sthd_swg (po_sthd h.after)
  have hbb := h.swg_barriers
  by_cases hread : ex.R e₁
  · exact locord_read hs hread hn₁ hn₂ hb
  have hrw := sloc_rw hs
  have hw : ex.W e₁ := by
    refine ⟨hrw.1.1, ?_⟩
    have h' := hrw.1.2
    simp only [MemEvent.isAccess, Bool.or_eq_true] at h'
    exact h'.resolve_left fun hR => hread ⟨hrw.1.1, hR⟩
  -- the availability operation `a`, with what follows from it
  obtain ⟨a, hinc, hava, hae, hab, hwga⟩ : ∃ a, ex.selfInc e₁ a ∧ ex.avwg a a ∧ ex.hb a e₂
      ∧ ex.hb a b₂ ∧ ex.swg a b₂ := by
    rcases hav hw with ha | ha
    · refine ⟨e₁, selfInc_refl hs (.inl ?_), avwg_refl ha, hb, h.hb_to h₁, swg_trans hwg₁ hbb⟩
      rcases ha.1 with ha' | ha'
      · exact ha'
      · -- a release atomic is a write with implicit availability
        have hsem := ha'.2
        have hacc := access_not_cbar hrw.1.2
        refine ⟨ha'.1, ?_⟩
        have hF : (ex.ev e₁).isF = false := by
          have hx := hw.2
          simp only [MemEvent.isF, MemEvent.isBarrier]
          unfold MemEvent.isW at hx
          cases hk : (ex.ev e₁).kind <;> simp_all
        simp only [MemEvent.isSEMAV, MemEvent.isREL, hF, Bool.or_false, Bool.and_eq_true] at hsem
        simp [MemEvent.isAV, hsem.1.2.1, hsem.1.2.2]
    · refine ⟨b₁, selfInc_av h.first h₁ h.before ha, avwg_refl ⟨.inr ha, h.first.scopeWg⟩,
        h.hb_from h₂, h.hb_barriers, hbb⟩
  have hwgae : ex.swg a e₂ := swg_trans hwga hwg₂
  have hprefix : ∀ {x}, ex.hb a x → ex.swg a x →
      (⟦ex.W ∩ ex.NONPRIV⟧ ⨾ ex.selfInc ⨾ ex.avwg ⨾ (ex.hb ∩ ex.swg)) e₁ x := by
    intro x h1 h2
    rw [Rel.stor_comp]
    exact ⟨⟨hw, hn₁⟩, a, hinc, a, hava, h1, h2⟩
  refine ⟨hs, .inl (.inl (.inr ⟨hr, ?_⟩))⟩
  by_cases hR : ex.R e₂
  · -- read after write, through the workgroup domain
    refine .inl (.inl (.inl (.inl (.inr ?_))))
    rcases hvis hR with hv | hv
    · have hvis' : ex.VIS e₂ := by
        rcases hv.1 with hv' | hv'
        · exact hv'
        · have hsem := hv'.2
          refine ⟨hv'.1, ?_⟩
          have hF : (ex.ev e₂).isF = false := by
            have hx := hR.2
            simp only [MemEvent.isF, MemEvent.isBarrier]
            unfold MemEvent.isR at hx
            cases hk : (ex.ev e₂).kind <;> simp_all
          simp only [MemEvent.isSEMVIS, MemEvent.isACQ, hF, Bool.or_false, Bool.and_eq_true] at hsem
          simp [MemEvent.isVIS, hsem.1.2.1, hsem.1.2.2]
      exact ⟨e₂, hprefix hae hwgae, e₂, viswg_refl hv, e₂,
        selfInc_refl (sloc_symm hs) (.inr hvis'), rfl, hR, hn₂⟩
    · exact ⟨b₂, hprefix hab hwga, b₂, viswg_refl ⟨.inr hv, h.second.scopeWg⟩, e₂,
        selfInc_vis h.second h₂ h.after hv, rfl, hR, hn₂⟩
  · -- write after write, through the workgroup domain
    have hW : ex.W e₂ := by
      refine ⟨hrw.2.1, ?_⟩
      have h' := hrw.2.2
      simp only [MemEvent.isAccess, Bool.or_eq_true] at h'
      exact h'.resolve_left fun hR' => hR ⟨hrw.2.1, hR'⟩
    refine .inl (.inl (.inl (.inl (.inl (.inr ?_)))))
    exact ⟨e₂, hprefix hae hwgae, rfl, hW, hn₂⟩

/-- Location-ordered accesses do not race, in either direction. -/
theorem not_dr_of_locord {i j : Nat} (h : ex.locord i j) : ¬ ex.dr i j ∧ ¬ ex.dr j i :=
  ⟨fun hd => hd.2.2 (.inl h), fun hd => hd.2.2 (.inr h)⟩

/-- **Accesses on either side of a workgroup barrier do not race.** -/
theorem controlBarrier_noRace {c : SemClass} {e₁ b₁ b₂ e₂ : Nat} (h : AcrossBarrier ex c e₁ b₁ b₂ e₂)
    (h₁ : ex.SC [c] e₁) (h₂ : ex.SC [c] e₂) (hn₁ : ex.NONPRIV e₁) (hn₂ : ex.NONPRIV e₂)
    (hr : ex.sref e₁ e₂)
    (hav : ex.W e₁ → MadeAvailable ex e₁ b₁) (hvis : ex.R e₂ → MadeVisible ex e₂ b₂) :
    ¬ ex.dr e₁ e₂ ∧ ¬ ex.dr e₂ e₁ := by
  constructor
  · intro hd
    exact (not_dr_of_locord (controlBarrier_locord h h₁ h₂ hn₁ hn₂ hd.1 hr hav hvis)).1 hd
  · intro hd
    exact (not_dr_of_locord
      (controlBarrier_locord h h₁ h₂ hn₁ hn₂ (sloc_symm hd.1) hr hav hvis)).2 hd

/-! ## Reads are determined by location order -/

theorem at_intro {r : Rel} {c : Cell} {i j : Nat} (h : r i j) (hi : ex.touch c i) (hj : ex.touch c j) :
    ex.at_ r c i j := ⟨h, hi, hj⟩

/-- The source recorded for a byte is a write to that byte with the value read. -/
theorem source_spec (hwf : ex.WellFormed) {c : Cell} {r w : Nat} (h : ex.rfAt c w r) :
    ex.W w ∧ ex.touch c w ∧ w ≠ r ∧ (ex.ev w).writtenByte ex.layout c = (ex.ev r).readByte ex.layout c := by
  obtain ⟨hwn, hrn, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hR, ht⟩, hsrc⟩ := hp
  have ht' := touches_iff.1 ht
  have hk : (ex.ev r).offset ex.layout c < (ex.ev r).readWidth := by
    simp only [MemEvent.offset, MemEvent.readWidth, hR, ite_true]; omega
  have hok := hwf.rfSource r hrn _ hk
  have hcell : (ex.ev r).cell ex.layout ((ex.ev r).offset ex.layout c) = c := by
    obtain ⟨-, h2, h3, h5, -⟩ := ht'
    obtain ⟨hm, al, ad⟩ := c
    simp only at h2 h3 h5
    subst h2 h3
    simp only [MemEvent.cell, MemEvent.offset, Cell.mk.injEq, true_and]
    omega
  rw [hsrc] at hok
  simp only [srcOk, hcell, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  refine ⟨⟨hwn, hok.1.1.2⟩, ⟨hwn, hok.1.2⟩, ?_, hok.2⟩
  intro he
  have := hok.1.1.1.2
  rw [he, Bool.eq_false_iff] at this
  exact this (Nat.beq_refl r)

/-- Every byte of a read comes from a write or from initial memory. -/
theorem source_cases (hwf : ex.WellFormed) {c : Cell} {r : Nat} (hR : ex.R r) (ht : ex.touch c r) :
    ex.initAt c r ∨ ∃ w, ex.rfAt c w r := by
  have ht' := touches_iff.1 ht.2
  have hk : (ex.ev r).offset ex.layout c < (ex.ev r).readWidth := by
    simp only [MemEvent.offset, MemEvent.readWidth, hR.2, ite_true]; omega
  have hok := hwf.rfSource r hR.1 _ hk
  cases hsrc : ex.src r ((ex.ev r).offset ex.layout c) with
  | none => exact .inl ⟨hR.1, by simp [hR.2, ht.2, hsrc]⟩
  | some w =>
    rw [hsrc] at hok
    simp only [srcOk, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hok
    exact .inr ⟨w, hok.1.1.1.1, hR.1, by simp [hR.2, ht.2, hsrc]⟩

theorem fr_of_init {c : Cell} {r w : Nat} (hi : ex.initAt c r) (hw : ex.W w) (ht : ex.touch c w)
    (hne : r ≠ w) : ex.frAt c r w := ⟨.inr ⟨hi, hw, ht⟩, hne⟩

theorem fr_of_locord {c : Cell} {r w w' : Nat} (hwf : ex.WellFormed) (hrf : ex.rfAt c w r)
    (hl : ex.locord w w') (hw' : ex.W w') (ht : ex.touch c w') (hne : r ≠ w') : ex.frAt c r w' :=
  have hs := source_spec hwf hrf
  ⟨.inl (.inl ⟨w, hrf, ⟨hs.1, hw'⟩, hl, hs.2.1, ht⟩), hne⟩

theorem fr_of_asmo {c : Cell} {r w w' : Nat} (hwf : ex.WellFormed) (hrf : ex.rfAt c w r)
    (hl : ex.asmo w w') (ht : ex.touch c w') (hne : r ≠ w') : ex.frAt c r w' :=
  have hs := source_spec hwf hrf
  ⟨.inl (.inr ⟨w, hrf, hl, hs.2.1, ht⟩), hne⟩

/-- **Reads are determined by location order.** If the write `w` is location-ordered before the read `r`
and every other write to byte `c` is ordered before `w` or after `r`, every consistent execution reads
byte `c` from `w`. -/
theorem read_from_last_write (hc : VulkanConsistent ex) {c : Cell} {w r : Nat}
    (hW : ex.W w) (hR : ex.R r) (htw : ex.touch c w) (htr : ex.touch c r) (hwr : ex.locord w r)
    (hother : ∀ w', ex.W w' → ex.touch c w' → w' ≠ w → ex.locord w' w ∨ ex.locord r w') :
    ex.rfAt c w r := by
  have hacy := hc.coherence c
  have hne : r ≠ w := by
    rintro rfl
    exact hacy.irrefl r (.inl (.inl (.inl (at_intro hwr htw htw))))
  have hlo := at_intro hwr htw htr
  rcases source_cases hc.wf hR htr with hi | ⟨w', hrf⟩
  · exact (hacy.not_two (.inl (.inl (.inl hlo))) (.inl (.inr (fr_of_init hi hW htw hne)))).elim
  · by_cases hw' : w' = w
    · exact hw' ▸ hrf
    · have hs := source_spec hc.wf hrf
      rcases hother w' hs.1 hs.2.1 hw' with h | h
      · exact (hacy.not_two (.inl (.inl (.inl hlo)))
          (.inl (.inr (fr_of_locord hc.wf hrf h hW htw hne)))).elim
      · exact (hacy.not_two (.inl (.inl (.inr hrf)))
          (.inl (.inl (.inl (at_intro h htr hs.2.1))))).elim

/-! ## Barrier epochs -/

/-- One workgroup runs in lockstep through `epochs` dynamic workgroup barriers, numbered `0, 1, …`: every
thread takes part in every barrier, and an access of epoch `k` comes after exactly the barriers numbered
below `k`. Every barrier has acquire-release semantics covering the shared storage that is accessed. -/
structure BarrierEpochs (ex : Exec) (epochs : Nat) (epoch : Nat → Nat) : Prop where
  sameWorkgroup : ∀ i j, ex.RW i → ex.RW j → ex.swg i j
  participates : ∀ i, ex.RW i → ∀ k, k < epochs →
    ∃ b, ex.sthd i b ∧ (ex.ev b).kind = .controlBarrier k .workgroup
  ordered : ∀ i b k, ex.RW i → ex.sthd i b → (ex.ev b).kind = .controlBarrier k .workgroup →
    (ex.po b i ↔ k < epoch i)
  epoch_le : ∀ i, ex.RW i → epoch i ≤ epochs
  full : ∀ i c b k, ex.SC [c] i → ex.NONPRIV i → b < ex.size →
    (ex.ev b).kind = .controlBarrier k .workgroup → FullBarrier ex c b

/-- Shared accesses across the epochs carry availability and visibility operations, on themselves or on
every barrier. -/
structure EpochsVisible (ex : Exec) : Prop where
  av : ∀ w, ex.W w → ex.NONPRIV w → ex.AVWG w ∨
    ∀ b k, b < ex.size → (ex.ev b).kind = .controlBarrier k .workgroup → ex.SEMAV b
  vis : ∀ r, ex.R r → ex.NONPRIV r → ex.VISWG r ∨
    ∀ b k, b < ex.size → (ex.ev b).kind = .controlBarrier k .workgroup → ex.SEMVIS b

namespace BarrierEpochs

variable {epochs : Nat} {epoch : Nat → Nat}

/-- Accesses of different threads in different epochs are on either side of a common barrier. -/
theorem across (h : BarrierEpochs ex epochs epoch) (hwf : ex.WellFormed) {c : SemClass} {i j : Nat}
    (hi : ex.SC [c] i) (hj : ex.SC [c] j) (hni : ex.NONPRIV i) (hlt : epoch i < epoch j)
    (ht : (ex.ev i).thread ≠ (ex.ev j).thread) : ∃ b₁ b₂, AcrossBarrier ex c i b₁ b₂ j := by
  have hai : ex.RW i := ⟨hi.1, by have := hi.2; rw [Bool.and_eq_true] at this; exact this.1⟩
  have haj : ex.RW j := ⟨hj.1, by have := hj.2; rw [Bool.and_eq_true] at this; exact this.1⟩
  have hk : epoch i < epochs := Nat.lt_of_lt_of_le hlt (h.epoch_le j haj)
  obtain ⟨b₁, hs₁, hk₁⟩ := h.participates i hai _ hk
  obtain ⟨b₂, hs₂, hk₂⟩ := h.participates j haj _ hk
  have hF₁ := h.full i c b₁ _ hi hni hs₁.2.1 hk₁
  have hF₂ := h.full i c b₂ _ hi hni hs₂.2.1 hk₂
  refine ⟨b₁, b₂, hF₁, hF₂, ?_, ?_, (h.ordered j b₂ _ haj hs₂ hk₂).2 hlt, ht⟩
  · refine ⟨hs₁.2.1, hs₂.2.1, ?_⟩
    have hwg : ex.swg b₁ b₂ :=
      swg_trans (swg_symm (sthd_swg hs₁)) (swg_trans (h.sameWorkgroup i j hai haj) (sthd_swg hs₂))
    simp only [sameBarrier, cbarKey, hk₁, hk₂, Bool.and_eq_true, beq_self_eq_true, and_true]
    exact ⟨Nat.beq_refl _, hwg.2.2⟩
  · have hne : i ≠ b₁ := by
      rintro rfl
      have := access_not_cbar hai.2
      simp [MemEvent.isCBAR, hk₁] at this
    rcases po_total hwf hs₁ hne with hp | hp
    · exact hp
    · exact absurd ((h.ordered i b₁ _ hai hs₁ hk₁).1 hp) (Nat.lt_irrefl _)

/-- Same-location accesses in increasing epochs are location-ordered. -/
theorem locord_of_lt (h : BarrierEpochs ex epochs epoch) (hv : EpochsVisible ex) (hwf : ex.WellFormed)
    {c : SemClass} {i j : Nat} (hi : ex.SC [c] i) (hj : ex.SC [c] j) (hni : ex.NONPRIV i)
    (hnj : ex.NONPRIV j) (hs : ex.sloc i j) (hr : ex.sref i j) (hlt : epoch i < epoch j) :
    ex.locord i j := by
  by_cases ht : (ex.ev i).thread = (ex.ev j).thread
  · have hrw := sloc_rw hs
    have hth : ex.sthd i j := sthd_iff.2 ⟨hrw.1.1, hrw.2.1, ht⟩
    have hne : i ≠ j := by rintro rfl; exact absurd hlt (Nat.lt_irrefl _)
    rcases po_total hwf hth hne with hp | hp
    · exact locord_sameThread hs hr hp
    · -- a barrier numbered `epoch i` would be before `j` and not before `i`
      exfalso
      obtain ⟨b, hsb, hkb⟩ := h.participates j hrw.2 _ (Nat.lt_of_lt_of_le hlt (h.epoch_le j hrw.2))
      have h1 := (h.ordered j b _ hrw.2 hsb hkb).2 hlt
      have h2 : ex.po b i := by
        rw [po_iff] at *
        exact ⟨h1.1, hp.2.1, h1.2.2.1.trans hp.2.2.1, Nat.lt_trans h1.2.2.2 hp.2.2.2⟩
      exact absurd ((h.ordered i b _ hrw.1 (sthd_trans hth hsb) hkb).1 h2) (Nat.lt_irrefl _)
  · obtain ⟨b₁, b₂, hab⟩ := h.across hwf hi hj hni hlt ht
    refine controlBarrier_locord hab hi hj hni hnj hs hr (fun hW => ?_) (fun hR => ?_)
    · obtain ⟨d, hd⟩ := hab.first.kind
      exact (hv.av i hW hni).imp (fun h => h) (fun h => h b₁ d hab.first.lt hd)
    · obtain ⟨d, hd⟩ := hab.second.kind
      exact (hv.vis j hR hnj).imp (fun h => h) (fun h => h b₂ d hab.second.lt hd)

end BarrierEpochs

/-- The accesses of byte `c` are shared accesses of one storage class through one reference. -/
structure SharedCell (ex : Exec) (c : Cell) (s : SemClass) : Prop where
  cls : ∀ i, ex.touch c i → ex.SC [s] i
  nonpriv : ∀ i, ex.touch c i → ex.NONPRIV i
  ref : ∀ i j, ex.touch c i → ex.touch c j → ex.sref i j

/-- **Barrier-epoch confluence.** Let `w` be the last write to byte `c` in its epoch, all of whose writes
to `c` are in one thread, and let `r` read `c` in a later epoch with no write to `c` in between. Then in
every consistent execution `r` reads byte `c` from `w`: the result does not depend on the schedule. -/
theorem barrier_epoch_unique_read_source (hc : VulkanConsistent ex) {epochs : Nat} {epoch : Nat → Nat}
    (he : BarrierEpochs ex epochs epoch) (hv : EpochsVisible ex) {c : Cell} {s : SemClass}
    (hcell : SharedCell ex c s) {w r : Nat} (hW : ex.W w) (hR : ex.R r)
    (htw : ex.touch c w) (htr : ex.touch c r) (hlt : epoch w < epoch r)
    (hlast : ∀ w', ex.W w' → ex.touch c w' → epoch w' = epoch w → w' ≠ w → ex.po w' w)
    (hnone : ∀ w', ex.W w' → ex.touch c w' → epoch w < epoch w' → epoch r < epoch w' ∨ ex.po r w') :
    ex.rfAt c w r := by
  have lo : ∀ {i j}, ex.touch c i → ex.touch c j → epoch i < epoch j → ex.locord i j :=
    fun hi hj h => he.locord_of_lt hv hc.wf (hcell.cls _ hi) (hcell.cls _ hj) (hcell.nonpriv _ hi)
      (hcell.nonpriv _ hj) (sloc_iff.2 ⟨c, hi, hj⟩) (hcell.ref _ _ hi hj) h
  have lp : ∀ {i j}, ex.touch c i → ex.touch c j → ex.po i j → ex.locord i j :=
    fun hi hj h => locord_sameThread (sloc_iff.2 ⟨c, hi, hj⟩) (hcell.ref _ _ hi hj) h
  refine read_from_last_write hc hW hR htw htr (lo htw htr hlt) fun w' hw' ht' hne => ?_
  rcases Nat.lt_trichotomy (epoch w') (epoch w) with h | h | h
  · exact .inl (lo ht' htw h)
  · exact .inl (lp ht' htw (hlast w' hw' ht' h hne))
  · rcases hnone w' hw' ht' h with h' | h'
    · exact .inr (lo htr ht' h')
    · exact .inr (lp htr ht' h')

/-- Two values that fit `w` bytes and agree on each of them are equal. -/
theorem eq_of_bytes {a b : UInt64} {w : Nat} (ha : a.toNat < 2 ^ (8 * w)) (hb : b.toNat < 2 ^ (8 * w))
    (h : ∀ k, k < w → byteOf a k = byteOf b k) : a = b := by
  apply UInt64.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8 * w
  · have hk := h (i / 8) (by omega)
    have := congrArg (fun n => n.testBit (i % 8)) hk
    simp only [byteOf, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.mod_lt i (by decide : 8 > 0), decide_true, Bool.true_and, Nat.div_add_mod] at this
    exact this
  · have hp : 2 ^ (8 * w) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hp)]

theorem sameFootprint_iff {L : Layout} {e f : MemEvent} : e.sameFootprint L f = true ↔
    e.overlaps L f = true ∧ (e.base L).addr = (f.base L).addr ∧ e.width = f.width := by
  simp [MemEvent.sameFootprint, and_assoc]

theorem touches_congr {L : Layout} {e f : MemEvent} (h : e.sameFootprint L f = true) (c : Cell) :
    e.touches L c = f.touches L c := by
  rw [sameFootprint_iff] at h
  obtain ⟨ho, ha, hw⟩ := h
  simp only [MemEvent.overlaps, Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, _⟩ := ho
  simp only [MemEvent.touches, h1, h2, h3, h4, ha, hw]

theorem cell_touches {L : Layout} {e : MemEvent} (h : e.isAccess = true) {k : Nat} (hk : k < e.width) :
    e.touches L (e.cell L k) = true ∧ e.offset L (e.cell L k) = k := by
  rw [touches_iff]
  simp only [MemEvent.cell, MemEvent.offset]
  refine ⟨⟨h, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | trivial | omega

theorem vals_lt (hwf : ex.WellFormed) {i : Nat} (h : ex.RW i) :
    (ex.ev i).readVal.toNat < 2 ^ (8 * (ex.ev i).width)
      ∧ (ex.ev i).writtenVal.toNat < 2 ^ (8 * (ex.ev i).width) := by
  have := hwf.accesses i h.1
  simp only [accessOk, h.2, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at this
  exact ⟨this.1.1.2, this.1.2⟩

/-- A read that takes every byte from a write with its footprint returns the value written. -/
theorem readVal_eq (hwf : ex.WellFormed) {w r : Nat} (hR : ex.R r) (hW : ex.W w)
    (hf : (ex.ev w).sameFootprint ex.layout (ex.ev r) = true)
    (h : ∀ c, ex.touch c r → ex.rfAt c w r) : (ex.ev r).readVal = (ex.ev w).writtenVal := by
  have hrw : ex.RW r := ⟨hR.1, isAccess_of_isR hR.2⟩
  have hww : ex.RW w := ⟨hW.1, isAccess_of_isW hW.2⟩
  have hf' := sameFootprint_iff.1 hf
  refine eq_of_bytes (vals_lt hwf hrw).1 (by rw [← hf'.2.2]; exact (vals_lt hwf hww).2) fun k hk => ?_
  have hc := cell_touches (L := ex.layout) hrw.2 hk
  have hs := (source_spec hwf (h _ ⟨hR.1, hc.1⟩)).2.2.2
  have hoff : (ex.ev w).offset ex.layout ((ex.ev r).cell ex.layout k) = k := by
    simp only [MemEvent.offset, MemEvent.cell, hf'.2.1]; omega
  simp only [MemEvent.writtenByte, MemEvent.readByte, hoff, hc.2] at hs
  exact hs.symm

/-- **Barrier-epoch confluence, on values.** When the hypotheses of `barrier_epoch_unique_read_source`
hold at every byte of a read whose footprint is that of the write, the read returns exactly the value
written in the earlier epoch. -/
theorem barrier_epoch_unique_read_value (hc : VulkanConsistent ex) {epochs : Nat} {epoch : Nat → Nat}
    (he : BarrierEpochs ex epochs epoch) (hv : EpochsVisible ex) {s : SemClass} {w r : Nat}
    (hW : ex.W w) (hR : ex.R r) (hf : (ex.ev w).sameFootprint ex.layout (ex.ev r) = true)
    (hcell : ∀ c, ex.touch c r → SharedCell ex c s) (hlt : epoch w < epoch r)
    (hlast : ∀ w', ex.W w' → ex.sloc w' w → epoch w' = epoch w → w' ≠ w → ex.po w' w)
    (hnone : ∀ w', ex.W w' → ex.sloc w' w → epoch w < epoch w' → epoch r < epoch w' ∨ ex.po r w') :
    (ex.ev r).readVal = (ex.ev w).writtenVal := by
  refine readVal_eq hc.wf hR hW hf fun c htr => ?_
  have htw : ex.touch c w := ⟨hW.1, (touches_congr hf c).trans htr.2⟩
  exact barrier_epoch_unique_read_source hc he hv (hcell c htr) hW hR htw htr hlt
    (fun w' h1 h2 => hlast w' h1 (sloc_iff.2 ⟨c, h2, htw⟩))
    (fun w' h1 h2 => hnone w' h1 (sloc_iff.2 ⟨c, h2, htw⟩))

/-- **Disjoint footprints per epoch give race freedom.** If within each epoch different threads never
touch a common byte unless both only read it, the whole execution is race-free, for any number of threads
and epochs. -/
theorem disjoint_footprint_epoch_raceFree (hwf : ex.WellFormed) {epochs : Nat} {epoch : Nat → Nat}
    (he : BarrierEpochs ex epochs epoch) (hv : EpochsVisible ex)
    (hshared : ∀ i j, ex.sloc i j → (ex.ev i).thread ≠ (ex.ev j).thread →
      ex.NONPRIV i ∧ ex.NONPRIV j ∧ ∃ s, ex.SC [s] i ∧ ex.SC [s] j)
    (href : ∀ i j, ex.sloc i j → ex.sref i j)
    (hdisj : ∀ i j, ex.W i → ex.RW j → epoch i = epoch j → (ex.ev i).thread ≠ (ex.ev j).thread →
      ¬ ex.sloc i j) :
    VulkanRaceFree ex := by
  rintro i j ⟨hs, ⟨⟨hconf, -⟩, hne⟩, hnl⟩
  have hrw := sloc_rw hs
  apply hnl
  by_cases ht : (ex.ev i).thread = (ex.ev j).thread
  · rcases po_total hwf (sthd_iff.2 ⟨hrw.1.1, hrw.2.1, ht⟩) hne with h | h
    · exact .inl (locord_sameThread hs (href i j hs) h)
    · exact .inr (locord_sameThread (sloc_symm hs) (sref_symm (href i j hs)) h)
  · obtain ⟨hni, hnj, s, hsi, hsj⟩ := hshared i j hs ht
    rcases Nat.lt_trichotomy (epoch i) (epoch j) with h | h | h
    · exact .inl (he.locord_of_lt hv hwf hsi hsj hni hnj hs (href i j hs) h)
    · exfalso
      rcases hconf with (⟨hW, _⟩ | ⟨hW, _⟩) | ⟨_, hW⟩
      · exact hdisj i j hW hrw.2 h ht hs
      · exact hdisj i j hW hrw.2 h ht hs
      · exact hdisj j i hW hrw.1 h.symm (Ne.symm ht) (sloc_symm hs)
    · exact .inr (he.locord_of_lt hv hwf hsj hsi hnj hni (sloc_symm hs) (sref_symm (href i j hs)) h)

/-! ## Aliasing

An access through one reference is not made available or visible to another by the shader, queue-family,
workgroup and subgroup domains. Only the device domain relates distinct references. -/

/-- A plain write is location-ordered before an access through another reference only by way of a
device-domain availability operation. -/
theorem aliased_locord {w e : Nat} (h : ex.locord w e) (hW : ¬ ex.R w) (hr : ¬ ex.sref w e) :
    ∃ a, ex.AVDEVICE a ∧ ex.hb w a := by
  rcases h.2 with ((((h | h) | h) | h) | h) | h
  · exact absurd h.2 hr
  · rw [Rel.stor_comp] at h; exact absurd h.1.1 hW
  · rw [Rel.stor_comp] at h; exact absurd h.1 hW
  · exact absurd h.1 hr
  · rw [Rel.stor_comp] at h
    obtain ⟨_, a, h1, h2⟩ := h
    rw [Rel.stor_comp] at h2
    exact ⟨a, h2.1, h1.1⟩
  · rw [Rel.stor_comp] at h
    obtain ⟨_, a, h1, h2⟩ := h
    rw [Rel.stor_comp] at h2
    exact ⟨a, h2.1, h1.1⟩

/-- **Reading a write through an alias is a data race** unless a device-domain availability operation
follows the write, whatever barriers, scopes, and availability and visibility semantics are used. -/
theorem aliased_read_races (hc : VulkanConsistent ex) {c : Cell} {w r : Nat} (hrf : ex.rfAt c w r)
    (hW : ¬ ex.R w) (hr : ¬ ex.sref w r) (hav : ∀ a, ex.AVDEVICE a → ¬ ex.hb w a) : ex.dr w r := by
  have hs := source_spec hc.wf hrf
  have hp := hrf.2.2
  simp only [Bool.and_eq_true] at hp
  have ht : ex.touch c r := ⟨hrf.2.1, hp.1.2⟩
  refine ⟨sloc_iff.2 ⟨c, hs.2.1, ht⟩, ⟨⟨.inl (.inr ⟨hs.1, hrf.2.1, hp.1.1⟩), ?_⟩, hs.2.2.1⟩, ?_⟩
  · exact fun hm => hr hm.1.1.1.2
  · rintro (h | h)
    · obtain ⟨a, ha, hwa⟩ := aliased_locord h hW hr
      exact hav a ha hwa
    · exact (hc.coherence c).not_two (.inl (.inl (.inr hrf))) (.inl (.inl (.inl (at_intro h ht hs.2.1))))

/-- **The device domain orders aliases.** A write, a device-domain availability operation, a device-domain
visibility operation and a read, each happening before the next, are location-ordered: no reference,
storage class or non-private access is required. -/
theorem deviceDomain_noRace {w a v r : Nat} (hW : ex.W w) (hR : ex.R r) (hs : ex.sloc w r)
    (ha : ex.AVDEVICE a) (hv : ex.VISDEVICE v) (h₁ : ex.hb w a) (h₂ : ex.hb a v) (h₃ : ex.hb v r) :
    ¬ ex.dr w r ∧ ¬ ex.dr r w := by
  have hrw := sloc_rw hs
  refine not_dr_of_locord ⟨hs, .inr ?_⟩
  exact ⟨w, ⟨rfl, hW⟩, a, ⟨h₁, .inl (.inl (.inl (.inl ⟨hrw.1, ha⟩)))⟩, a, ⟨rfl, ha⟩, v, h₂, v, ⟨rfl, hv⟩,
    r, ⟨h₃, .inl (.inl (.inl (.inr ⟨hv, hrw.2⟩)))⟩, rfl, hR⟩

/-! ## Atomic read-modify-write -/

/-- **RMW atomicity.** No mutually-ordered write comes between a read-modify-write and its source
(`empty rmw & (fre; coe)` in the Dat3M model). -/
theorem rmw_atomicity (hc : VulkanConsistent ex) {c : Cell} {w w' m : Nat} (hrf : ex.rfAt c w m)
    (h₁ : ex.asmo w w') (h₂ : ex.asmo w' m) (ht : ex.touch c w') : False := by
  have hne : m ≠ w' := by rintro rfl; exact h₂.2.2 rfl
  have htm : ex.touch c m := ⟨hrf.2.1, by have := hrf.2.2; simp only [Bool.and_eq_true] at this; exact this.1.2⟩
  exact (hc.coherence c).not_two (.inl (.inr (fr_of_asmo hc.wf hrf h₁ ht hne)))
    (.inr (at_intro h₂ ht htm))

/-- The events `S` are atomic read-modify-writes of the same bytes, mutually ordered, and what else writes those
bytes comes before all of them, as the host's writes before a dispatch do. -/
structure AtomicCounter (ex : Exec) (S : Nat → Prop) : Prop where
  read : ∀ m, S m → ex.R m
  write : ∀ m, S m → ex.W m
  mutord : ∀ m m', S m → S m' → m ≠ m' → ex.mutordatom m m'
  only : ∀ m w, S m → ex.W w → ex.sloc m w → S w ∨ ∀ m', S m' → ex.locord w m'

theorem before_getElem {l : List Nat} (hl : l.Nodup) {a b : Nat} (hab : a < b) (hb : b < l.length) :
    before l (l[a]'(by omega)) l[b] = true := by
  induction l generalizing a b with
  | nil => simp at hb
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem, decide_eq_true_eq]
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hb' : b < xs.length := by simpa using hb
    cases a with
    | zero => exact .inl ⟨rfl, by simp⟩
    | succ a => exact .inr (by simpa using ih hl.2 (by omega : a < b) hb')

theorem before_of_filter {p : Nat → Bool} {l : List Nat} {i j : Nat}
    (h : before (l.filter p) i j = true) : before l i j = true := by
  induction l with
  | nil => exact h
  | cons x xs ih =>
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem, decide_eq_true_eq]
    cases hp : p x with
    | false => rw [List.filter_cons_of_neg (by simp [hp])] at h; exact .inr (ih h)
    | true =>
      rw [List.filter_cons_of_pos hp] at h
      simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem,
        decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, (List.mem_filter.1 h2).1⟩
      · exact .inr (ih h)

theorem mutordatom_sameFootprint {i j : Nat} (h : ex.mutordatom i j) :
    (ex.ev i).sameFootprint ex.layout (ex.ev j) = true := h.1.1.1.1.2.2

/-- **Concurrent read-modify-writes form one chain.** In a consistent execution the read-modify-writes `S`
of a location can be listed `m₀, m₁, …` so that `m₀` reads initial memory or an earlier write that is not one of
them, and every `mₖ₊₁` reads the write of `mₖ`. -/
theorem atomic_rmw_chain_total_unique (hc : VulkanConsistent ex) {S : Nat → Prop}
    (hS : AtomicCounter ex S) : ∃ l : List Nat, l.Nodup ∧ (∀ m, m ∈ l ↔ S m) ∧
      ∀ (k : Nat) (hk : k < l.length) (c : Cell), ex.touch c l[k] →
        if h : k = 0 then ex.initAt c l[k] ∨ ∃ w₀, ¬ S w₀ ∧ (∀ m', S m' → ex.locord w₀ m') ∧ ex.rfAt c w₀ l[k]
        else ex.rfAt c (l[k - 1]'(by omega)) l[k] := by
  classical
  let l := ex.co.filter fun m => decide (S m)
  have hnd : l.Nodup := hc.wf.coNodup.sublist List.filter_sublist
  have hmem : ∀ m, m ∈ l ↔ S m := by
    intro m
    simp only [l, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hc.wf.coTotal m (hS.write m h).1 (hS.write m h).2, h⟩⟩
  have hasmo : ∀ {a b : Nat} (hab : a < b) (hb : b < l.length), ex.asmo (l[a]'(by omega)) l[b] := by
    intro a b hab hb
    have ha : a < l.length := by omega
    have hbef := before_getElem hnd hab hb
    have hSa := (hmem _).1 (List.getElem_mem ha)
    have hSb := (hmem _).1 (List.getElem_mem hb)
    have hne : l[a] ≠ l[b] := by
      intro he
      rw [he, before_irrefl hnd] at hbef; cases hbef
    have hm := hS.mutord _ _ hSa hSb hne
    have hf := (sameFootprint_iff.1 (mutordatom_sameFootprint hm)).1
    exact ⟨⟨⟨(hS.write _ hSa).1, (hS.write _ hSb).1, hf⟩, (hS.write _ hSa).1, (hS.write _ hSb).1,
      before_of_filter hbef⟩, hm⟩
  have htouch : ∀ {a b : Nat} (ha : a < l.length) (hb : b < l.length) {c : Cell},
      ex.touch c l[a] → ex.touch c l[b] := by
    intro a b ha hb c ht
    have hSa := (hmem _).1 (List.getElem_mem ha)
    have hSb := (hmem _).1 (List.getElem_mem hb)
    by_cases he : l[a] = l[b]
    · exact he ▸ ht
    · have hm := hS.mutord _ _ hSa hSb he
      exact ⟨(hS.write _ hSb).1, (touches_congr (mutordatom_sameFootprint hm) c).symm.trans ht.2⟩
  refine ⟨l, hnd, hmem, fun k hk c ht => ?_⟩
  have hacy := hc.coherence c
  have hSk := (hmem _).1 (List.getElem_mem hk)
  have hinj : ∀ {a b : Nat} (hab : a < b) (hb : b < l.length), l[a]'(by omega) ≠ l[b] := by
    intro a b hab hb he
    exact (hasmo hab hb).2.2 he
  rcases source_cases hc.wf (hS.read _ hSk) ht with hi | ⟨w, hrf⟩
  · -- reading initial memory: nothing can be earlier in the chain
    have hk0 : k = 0 := by
      apply Classical.byContradiction; intro hk0
      have h0 : 0 < k := by omega
      have ht0 : ex.touch c (l[0]'(by omega)) := htouch hk (by omega) ht
      have hS0 := (hmem _).1 (List.getElem_mem (by omega : 0 < l.length))
      exact hacy.not_two (.inl (.inr (fr_of_init hi (hS.write _ hS0) ht0 (hinj h0 hk).symm)))
        (.inr (at_intro (hasmo h0 hk) ht0 ht))
    simp only [hk0, dite_true]; exact .inl (hk0 ▸ hi)
  · -- reading from another member, which must be the immediate predecessor
    have hs := source_spec hc.wf hrf
    by_cases hSw : S w
    rotate_left
    · -- the source is an earlier write, over which the first member of the chain has already written
      have hpre := (hS.only _ w hSk hs.1 (sloc_iff.2 ⟨c, ht, hs.2.1⟩)).resolve_left hSw
      have hk0 : k = 0 := by
        apply Classical.byContradiction; intro hk0
        have h0 : 0 < k := by omega
        have ht0 : ex.touch c (l[0]'(by omega)) := htouch hk (by omega) ht
        have hS0 := (hmem _).1 (List.getElem_mem (by omega : 0 < l.length))
        exact hacy.not_two (.inl (.inr (fr_of_locord hc.wf hrf (hpre _ hS0) (hS.write _ hS0) ht0 (hinj h0 hk).symm)))
          (.inr (at_intro (hasmo h0 hk) ht0 ht))
      subst hk0
      simp only [dite_true]; exact .inr ⟨w, hSw, hpre, hrf⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((hmem w).2 hSw)
    have hak : a < k := by
      rcases Nat.lt_trichotomy a k with h | h | h
      · exact h
      · subst h; exact absurd rfl hs.2.2.1
      · exact (hacy.not_two (.inl (.inl (.inr hrf))) (.inr (at_intro (hasmo h ha) ht hs.2.1))).elim
    have hsucc : a + 1 = k := by
      apply Classical.byContradiction; intro hne
      have h1 : a + 1 < k := by omega
      exact rmw_atomicity hc hrf (hasmo (Nat.lt_succ_self a) (by omega)) (hasmo h1 hk)
        (htouch hk (by omega) ht)
    have hk0 : k ≠ 0 := by omega
    have hak' : a = k - 1 := by omega
    subst hak'
    simpa [hk0] using hrf

/-- **Tickets are unique.** `N` concurrent `atomicAdd(counter, 1)` operations on a counter that starts at
`v₀`, in initial memory or by an earlier write, return `v₀, v₀ + 1, …, v₀ + N - 1`, each exactly once: no slot is handed to two threads. -/
theorem atomicAdd_tickets (hc : VulkanConsistent ex) {S : Nat → Prop} (hS : AtomicCounter ex S)
    {v₀ : UInt64}
    (hinit : ∀ m c, S m → ex.initAt c m → (ex.init c).toNat = byteOf v₀ ((ex.ev m).offset ex.layout c))
    (hpre : ∀ m c w, S m → ¬ S w → ex.rfAt c w m →
      (ex.ev w).writtenByte ex.layout c = byteOf v₀ ((ex.ev m).offset ex.layout c))
    (hadd : ∀ m, S m → (ex.ev m).writtenVal.toNat
      = ((ex.ev m).readVal.toNat + 1) % 2 ^ (8 * (ex.ev m).width)) :
    ∃ l : List Nat, l.Nodup ∧ (∀ m, m ∈ l ↔ S m) ∧
      ((∀ m, S m → v₀.toNat + l.length ≤ 2 ^ (8 * (ex.ev m).width)) →
        (∀ (k : Nat) (hk : k < l.length), (ex.ev l[k]).readVal.toNat = v₀.toNat + k)
        ∧ ∀ m m', S m → S m' → (ex.ev m).readVal = (ex.ev m').readVal → m = m') := by
  obtain ⟨l, hnd, hmem, hch⟩ := atomic_rmw_chain_total_unique hc hS
  refine ⟨l, hnd, hmem, fun hfit => ?_⟩
  have hval : ∀ (k : Nat) (hk : k < l.length), (ex.ev l[k]).readVal.toNat = v₀.toNat + k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hSk := (hmem _).1 (List.getElem_mem hk)
      have hR := hS.read _ hSk
      have hrw : ex.RW l[0] := ⟨hR.1, isAccess_of_isR hR.2⟩
      have hv0 : v₀.toNat < 2 ^ (8 * (ex.ev l[0]).width) := by have := hfit _ hSk; omega
      have : (ex.ev l[0]).readVal = v₀ := by
        refine eq_of_bytes (vals_lt hc.wf hrw).1 hv0 fun j hj => ?_
        have hcl := cell_touches (L := ex.layout) hrw.2 hj
        have h0 := hch 0 hk _ ⟨hR.1, hcl.1⟩
        simp only [dite_true] at h0
        rcases h0 with hi | ⟨w₀, hn, -, hrf⟩
        · have hsrc := hi.2
          simp only [Bool.and_eq_true, beq_iff_eq] at hsrc
          have hok := hc.wf.rfSource _ hR.1 j (by simpa [MemEvent.readWidth, hR.2] using hj)
          rw [hcl.2] at hsrc
          rw [hsrc.2] at hok
          simp only [srcOk, beq_iff_eq] at hok
          rw [← hok, hinit _ _ hSk hi, hcl.2]
        · have hs := (source_spec hc.wf hrf).2.2.2
          rw [hpre _ _ _ hSk hn hrf] at hs
          simp only [MemEvent.readByte, hcl.2] at hs
          exact hs.symm
      rw [this]; rfl
    | succ k ih =>
      intro hk
      have hk' : k < l.length := by omega
      have hSk := (hmem _).1 (List.getElem_mem hk)
      have hSp := (hmem _).1 (List.getElem_mem hk')
      have hne : l[k] ≠ l[k + 1] := by
        intro he
        have := (List.Nodup.getElem_inj hnd).1 he; omega
      have hf := mutordatom_sameFootprint (hS.mutord _ _ hSp hSk hne)
      have hrv := readVal_eq hc.wf (hS.read _ hSk) (hS.write _ hSp) hf fun c ht => by
        simpa using hch (k + 1) hk c ht
      have hw := (sameFootprint_iff.1 hf).2.2
      have := hfit _ hSp
      rw [hrv, hadd _ hSp, ih hk', Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hval, fun m m' hm hm' he => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((hmem m).2 hm)
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ((hmem m').2 hm')
  have h1 := hval a ha
  have h2 := hval b hb
  rw [he, h2] at h1
  have : a = b := by omega
  subst this; rfl

/-! ## The event-level axiom of `spirv.als` -/

/-- Event-level from-read, as in `spirv.als`. -/
def frEvent (ex : Exec) : Rel :=
  ( ((ex.rf') ⁻¹ʳ ⨾ ((ex.W ×ˢ ex.W) ∩ ex.locord))
  ∪ ((ex.rf') ⁻¹ʳ ⨾ ex.asmo)
  ∪ (⟦ex.RFINIT⟧ ⨾ ex.sloc ⨾ ⟦ex.W⟧) ) \ Rel.id

/-- The setting of `spirv.als`: accesses that overlap have the same bytes, and a read has one source. -/
structure Uniform (ex : Exec) : Prop where
  footprint : ∀ i j, ex.sloc i j → ex.sameBytes i j
  source : ∀ r k k', k < (ex.ev r).width → k' < (ex.ev r).width → ex.src r k = ex.src r k'

theorem rf'_iff (hu : Uniform ex) {c : Cell} {w r : Nat} (ht : ex.touch c r) :
    ex.rf' w r ↔ ex.rfAt c w r := by
  have ht' := touches_iff.1 ht.2
  have ho : (ex.ev r).offset ex.layout c < (ex.ev r).width := by simp only [MemEvent.offset]; omega
  simp only [rf', rfAt, prel, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, ht.2]
  constructor
  · rintro ⟨h1, h2, h3, k, hk, h⟩; exact ⟨h1, h2, ⟨h3, trivial⟩, (hu.source r _ k ho hk).trans h⟩
  · rintro ⟨h1, h2, ⟨h3, -⟩, h⟩; exact ⟨h1, h2, h3, _, ho, h⟩

theorem RFINIT_iff (hu : Uniform ex) {c : Cell} {r : Nat} (ht : ex.touch c r) :
    ex.RFINIT r ↔ ex.initAt c r := by
  have ht' := touches_iff.1 ht.2
  have ho : (ex.ev r).offset ex.layout c < (ex.ev r).width := by simp only [MemEvent.offset]; omega
  simp only [RFINIT, initAt, isel, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, ht.2]
  constructor
  · rintro ⟨h1, h3, k, hk, h⟩; exact ⟨h1, ⟨h3, trivial⟩, (hu.source r _ k ho hk).trans h⟩
  · rintro ⟨h1, ⟨h3, -⟩, h⟩; exact ⟨h1, h3, _, ho, h⟩

/-- **The byte-level coherence axiom is the axiom of `spirv.als`** when overlapping accesses have equal
footprints and reads are not torn: `is_acyclic[locord + rf + fr + asmo]`. -/
theorem coherence_iff_eventLevel (hwf : ex.WellFormed) (hu : Uniform ex) :
    (∀ c, Rel.Acyclic (ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c))
      ↔ Rel.Acyclic (ex.locord ∪ ex.rf' ∪ ex.frEvent ∪ ex.asmo) := by
  -- a common byte transfers along `sloc`
  have move : ∀ {i j c}, ex.sloc i j → ex.touch c i → ex.touch c j := by
    intro i j c hs ht
    have hf := (hu.footprint i j hs).2.2
    exact ⟨hs.2.1, (touches_congr hf c).symm.trans ht.2⟩
  have rfTouch : ∀ {c w r}, ex.rfAt c w r → ex.touch c r := by
    intro c w r h
    have := h.2.2; simp only [Bool.and_eq_true] at this; exact ⟨h.2.1, this.1.2⟩
  have rfSloc : ∀ {w r}, ex.rf' w r → ex.sloc w r := by
    intro w r h
    have h' := h.2.2
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h'
    obtain ⟨hR, k, hk, _⟩ := h'
    have hc := cell_touches (L := ex.layout) (isAccess_of_isR hR) hk
    have hr := (rf'_iff hu ⟨h.2.1, hc.1⟩).1 h
    exact sloc_iff.2 ⟨_, (source_spec hwf hr).2.1, h.2.1, hc.1⟩
  have step : ∀ {c i j}, ex.touch c i →
      ((ex.locord ∪ ex.rf' ∪ ex.frEvent ∪ ex.asmo) i j →
        (ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c) i j ∧ ex.touch c j) := by
    intro c i j hi h
    rcases h with ((h | h) | ⟨((⟨w, h1, h2⟩ | ⟨w, h1, h2⟩) | h), hne⟩) | h
    · have hj := move h.1 hi; exact ⟨.inl (.inl (.inl ⟨h, hi, hj⟩)), hj⟩
    · have hj := move (rfSloc h) hi; exact ⟨.inl (.inl (.inr ((rf'_iff hu hj).1 h))), hj⟩
    · have hw := move (sloc_symm (rfSloc h1)) hi
      have hj := move h2.2.1 hw
      exact ⟨.inl (.inr ⟨.inl (.inl ⟨w, (rf'_iff hu hi).1 h1, h2.1, h2.2, hw, hj⟩), hne⟩), hj⟩
    · have hw := move (sloc_symm (rfSloc h1)) hi
      have hj := move h2.1.1 hw
      exact ⟨.inl (.inr ⟨.inl (.inr ⟨w, (rf'_iff hu hi).1 h1, h2, hw, hj⟩), hne⟩), hj⟩
    · rw [Rel.stor_comp, Rel.comp_stor] at h
      have hj := move h.2.1 hi
      exact ⟨.inl (.inr ⟨.inr ⟨(RFINIT_iff hu hi).1 h.1, h.2.2, hj⟩, hne⟩), hj⟩
    · have hj := move h.1.1 hi; exact ⟨.inr ⟨h, hi, hj⟩, hj⟩
  constructor
  · intro h i hi
    obtain ⟨c, hc⟩ : ∃ c, ex.touch c i := by
      have : ∀ {a b}, ((ex.locord ∪ ex.rf' ∪ ex.frEvent ∪ ex.asmo) ⁺ʳ) a b → ∃ c, ex.touch c b := by
        intro a b hab
        have last : ∃ x, (ex.locord ∪ ex.rf' ∪ ex.frEvent ∪ ex.asmo) x b := by
          cases hab with
          | single h => exact ⟨_, h⟩
          | tail _ h => exact ⟨_, h⟩
        obtain ⟨x, hx⟩ := last
        have : ∃ y, ex.sloc y b := by
          rcases hx with ((h | h) | ⟨((⟨w, _, h2⟩ | ⟨w, _, h2⟩) | h), _⟩) | h
          · exact ⟨_, h.1⟩
          · exact ⟨_, rfSloc h⟩
          · exact ⟨_, h2.2.1⟩
          · exact ⟨_, h2.1.1⟩
          · rw [Rel.stor_comp, Rel.comp_stor] at h; exact ⟨_, h.2.1⟩
          · exact ⟨_, h.1.1⟩
        obtain ⟨y, hy⟩ := this
        obtain ⟨c, _, hc⟩ := sloc_iff.1 hy
        exact ⟨c, hc⟩
      exact this hi
    have lift : ∀ {b}, ((ex.locord ∪ ex.rf' ∪ ex.frEvent ∪ ex.asmo) ⁺ʳ) i b →
        ((ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c) ⁺ʳ) i b ∧ ex.touch c b := by
      intro b hb
      induction hb with
      | single h1 => have := step hc h1; exact ⟨.single this.1, this.2⟩
      | tail _ h1 ih => have := step ih.2 h1; exact ⟨.tail ih.1 this.1, this.2⟩
    exact h c i (lift hi).1
  · intro h c
    refine Rel.Acyclic.mono ?_ h
    rintro i j (((h | h) | ⟨((⟨w, h1, h2⟩ | ⟨w, h1, h2⟩) | h), hne⟩) | h)
    · exact .inl (.inl (.inl h.1))
    · exact .inl (.inl (.inr ((rf'_iff hu (rfTouch h)).2 h)))
    · exact .inl (.inr ⟨.inl (.inl ⟨w, (rf'_iff hu (rfTouch h1)).2 h1, h2.1, h2.2.1⟩), hne⟩)
    · exact .inl (.inr ⟨.inl (.inr ⟨w, (rf'_iff hu (rfTouch h1)).2 h1, h2.1⟩), hne⟩)
    · have hi : ex.touch c i := by
        have := h.1.2; simp only [Bool.and_eq_true] at this; exact ⟨h.1.1, this.1.2⟩
      refine .inl (.inr ⟨.inr ?_, hne⟩)
      rw [Rel.stor_comp, Rel.comp_stor]
      exact ⟨(RFINIT_iff hu hi).2 h.1, sloc_iff.2 ⟨c, hi, h.2.2⟩, h.2.1⟩
    · exact .inr h.1

end Exec

#leanspv_verify_axioms Exec.FullBarrier.of_operands
#leanspv_verify_axioms Exec.controlBarrier_synchronizes_workgroup
#leanspv_verify_axioms Exec.controlBarrier_noRace
#leanspv_verify_axioms Exec.read_from_last_write
#leanspv_verify_axioms Exec.barrier_epoch_unique_read_source
#leanspv_verify_axioms Exec.barrier_epoch_unique_read_value
#leanspv_verify_axioms Exec.disjoint_footprint_epoch_raceFree
#leanspv_verify_axioms Exec.aliased_locord
#leanspv_verify_axioms Exec.aliased_read_races
#leanspv_verify_axioms Exec.deviceDomain_noRace
#leanspv_verify_axioms Exec.rmw_atomicity
#leanspv_verify_axioms Exec.atomic_rmw_chain_total_unique
#leanspv_verify_axioms Exec.atomicAdd_tickets
#leanspv_verify_axioms Exec.coherence_iff_eventLevel

end LeanSpv.Memory
