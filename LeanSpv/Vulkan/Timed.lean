import LeanSpv.Memory.DrfTheorems

/-!
# Executions explained by a time order are consistent (`LeanSpv.Vulkan.Timed`)

`timed_consistent`: assign each event of an execution without atomics a time, such that program order and
queue synchronization go forward in time, the participants of a barrier share an instant, and every read
returns the latest write. Then the execution satisfies the Vulkan memory model. So whatever an interleaving
of the invocations can do, the model allows, and an execution can be shown consistent by comparing pairs of
events, where the general checker computes transitive closures.
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Memory LeanSpv.Memory.Exec

variable {ex : Exec} {τ : Nat → Nat}

/-- `τ` is a time order that explains `ex`. -/
structure Timed (ex : Exec) (τ : Nat → Nat) : Prop where
  noAtomic : ∀ i, ¬ ex.A i
  po : ∀ i j, ex.po i j → τ i < τ j
  bar : ∀ i j, ex.scbarinst i j → τ i = τ j
  ssw : ∀ i j, ex.sysSync i j → τ i < τ j
  /-- A read is later than its source, and no other write is between them. -/
  rf : ∀ c w r, ex.rfAt c w r → τ w < τ r ∧ ∀ w', ex.W w' → ex.touch c w' → τ w' ≤ τ w ∨ τ r < τ w'
  /-- A read of initial memory is earlier than all writes. -/
  init : ∀ c r, ex.initAt c r → ∀ w, ex.W w → ex.touch c w → τ r < τ w

/-- Later, or simultaneous barriers. -/
def Later (ex : Exec) (τ : Nat → Nat) (i j : Nat) : Prop := τ i < τ j ∨ (τ i = τ j ∧ ex.CBAR i ∧ ex.CBAR j)

/-- `Later`, or the same event. -/
def NotBefore (ex : Exec) (τ : Nat → Nat) (i j : Nat) : Prop := i = j ∨ Later ex τ i j

theorem Later.trans {i j k : Nat} (h : Later ex τ i j) (h' : Later ex τ j k) : Later ex τ i k := by
  rcases h with h | ⟨h, a, b⟩ <;> rcases h' with h' | ⟨h', c, d⟩
  · exact .inl (Nat.lt_trans h h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h', a, d⟩

theorem NotBefore.later {i j k : Nat} (h : NotBefore ex τ i j) (h' : Later ex τ j k) : Later ex τ i k := by
  rcases h with rfl | h
  · exact h'
  · exact h.trans h'

theorem Later.notBefore {i j k : Nat} (h : Later ex τ i j) (h' : NotBefore ex τ j k) : Later ex τ i k := by
  rcases h' with rfl | h'
  · exact h
  · exact h.trans h'

theorem NotBefore.trans {i j k : Nat} (h : NotBefore ex τ i j) (h' : NotBefore ex τ j k) :
    NotBefore ex τ i k := by
  rcases h with rfl | h
  · exact h'
  · exact .inr (h.notBefore h')

/-- Out of an access, later is strictly later. -/
theorem Later.of_access {i j : Nat} (h : Later ex τ i j) (hi : ex.RW i) : τ i < τ j := by
  rcases h with h | ⟨-, hc, -⟩
  · exact h
  · have h1 : (ex.ev i).isCBAR = true := hc.2
    rw [access_not_cbar hi.2] at h1; cases h1

namespace Timed

variable (h : Timed ex τ)
include h

theorem rcpo {i j : Nat} (hp : (Rel.rc ex.po) i j) : NotBefore ex τ i j := by
  rcases hp with hp | hp
  · exact .inr (.inl (h.po _ _ hp))
  · exact .inl hp

theorem later_sw {i j : Nat} (hs : ex.sw i j) : Later ex τ i j := by
  obtain ⟨-, hs⟩ := hs
  rcases hs with (((hs | hs) | hs) | hs) | hs
  · obtain ⟨_, ⟨rfl, _, hA⟩, _⟩ := hs; exact absurd hA (h.noAtomic _)
  · obtain ⟨_, _, _, _, _, ⟨rfl, hA, _⟩, _⟩ := hs; exact absurd hA (h.noAtomic _)
  · obtain ⟨_, ⟨rfl, _, hA⟩, _⟩ := hs; exact absurd hA (h.noAtomic _)
  · obtain ⟨_, _, _, _, _, ⟨rfl, hA, _⟩, _⟩ := hs; exact absurd hA (h.noAtomic _)
  · obtain ⟨_, ⟨rfl, _⟩, a, h1, _, ⟨rfl, ha⟩, b, ⟨⟨hb, _⟩, _⟩, _, ⟨rfl, hb'⟩, _, h2, ⟨rfl, _⟩⟩ := hs
    exact ((h.rcpo h1).later (.inr ⟨h.bar _ _ hb, ha, hb'⟩)).notBefore (h.rcpo h2)

theorem later_hb {i j : Nat} (hs : ex.hb i j) : Later ex τ i j := by
  rcases hs with ⟨M, -, hs⟩ | hs
  · have step : ∀ {a b}, ex.ithbStep M a b → Later ex τ a b := by
      rintro a b (((hx | ⟨_, ⟨rfl, _⟩, _, hx, ⟨rfl, _⟩⟩) | ⟨_, ⟨rfl, _⟩, _, hx, ⟨rfl, _⟩⟩) |
        ⟨_, ⟨rfl, _⟩, _, hx, ⟨rfl, _⟩⟩)
      · exact .inl (h.ssw _ _ hx)
      · exact h.later_sw hx
      · exact .inl (h.po _ _ hx)
      · exact .inl (h.po _ _ hx)
    induction hs with
    | single h1 => exact step h1
    | tail _ h1 ih => exact ih.trans (step h1)
  · exact .inl (h.po _ _ hs)

theorem later_ssw {i j : Nat} (hs : (ex.sysSync ⁺ʳ) i j) : Later ex τ i j := by
  induction hs with
  | single h1 => exact .inl (h.ssw _ _ h1)
  | tail _ h1 ih => exact ih.trans (.inl (h.ssw _ _ h1))

omit h in
theorem of_chained {r : Rel} (hr : ∀ i j, r i j → NotBefore ex τ i j) {i j : Nat} (hc : ex.chained r i j) :
    NotBefore ex τ i j := by
  unfold chained at hc
  split at hc
  · exact hr _ _ hc
  · exact hr _ _ hc.1

theorem of_rc_comp {av : Rel} (ha : ∀ i j, av i j → NotBefore ex τ i j) {s t : Rel} {i j : Nat}
    (hc : Rel.rc (av ⨾ (ex.hb ∩ s ∩ t)) i j) : NotBefore ex τ i j := by
  rcases hc with ⟨k, h1, ⟨h2, _⟩, _⟩ | hc
  · exact .inr ((ha _ _ h1).later (h.later_hb h2))
  · exact .inl hc

theorem of_rc_comp' {vis : Rel} (hv : ∀ i j, vis i j → NotBefore ex τ i j) {s t : Rel} {i j : Nat}
    (hc : Rel.rc ((ex.hb ∩ s ∩ t) ⨾ vis) i j) : NotBefore ex τ i j := by
  rcases hc with ⟨k, ⟨⟨h2, _⟩, _⟩, h1⟩ | hc
  · exact .inr ((h.later_hb h2).notBefore (hv _ _ h1))
  · exact .inl hc

omit h in
theorem avsg_ (i j : Nat) (hx : ex.avsg i j) : NotBefore ex τ i j := .inl hx.1
theorem avToWg_ (i j : Nat) (hx : ex.avToWg i j) : NotBefore ex τ i j := h.of_rc_comp avsg_ hx
theorem avwg_ (i j : Nat) (hx : ex.avwg i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, ⟨rfl, _⟩⟩ := hx; exact of_chained h.avToWg_ h1
theorem avToQf_ (i j : Nat) (hx : ex.avToQf i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, h2⟩ := hx; exact (h.avToWg_ _ _ h1).trans (h.of_rc_comp h.avwg_ h2)
theorem avqf_ (i j : Nat) (hx : ex.avqf i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, ⟨rfl, _⟩⟩ := hx; exact of_chained h.avToQf_ h1
theorem avToSh_ (i j : Nat) (hx : ex.avToSh i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, h2⟩ := hx; exact (h.avToQf_ _ _ h1).trans (h.of_rc_comp h.avqf_ h2)
theorem avsh_ (i j : Nat) (hx : ex.avsh i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, ⟨rfl, _⟩⟩ := hx; exact of_chained h.avToSh_ h1

omit h in
theorem vissg_ (i j : Nat) (hx : ex.vissg i j) : NotBefore ex τ i j := .inl hx.1
theorem visFromWg_ (i j : Nat) (hx : ex.visFromWg i j) : NotBefore ex τ i j := h.of_rc_comp' vissg_ hx
theorem viswg_ (i j : Nat) (hx : ex.viswg i j) : NotBefore ex τ i j := by
  obtain ⟨_, ⟨rfl, _⟩, h1⟩ := hx; exact of_chained h.visFromWg_ h1
theorem visFromQf_ (i j : Nat) (hx : ex.visFromQf i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, h2⟩ := hx; exact (h.of_rc_comp' h.viswg_ h1).trans (h.visFromWg_ _ _ h2)
theorem visqf_ (i j : Nat) (hx : ex.visqf i j) : NotBefore ex τ i j := by
  obtain ⟨_, ⟨rfl, _⟩, h1⟩ := hx; exact of_chained h.visFromQf_ h1
theorem visFromSh_ (i j : Nat) (hx : ex.visFromSh i j) : NotBefore ex τ i j := by
  obtain ⟨_, h1, h2⟩ := hx; exact (h.of_rc_comp' h.visqf_ h1).trans (h.visFromQf_ _ _ h2)
theorem vissh_ (i j : Nat) (hx : ex.vissh i j) : NotBefore ex τ i j := by
  obtain ⟨_, ⟨rfl, _⟩, h1⟩ := hx; exact of_chained h.visFromSh_ h1

theorem waw_ {av ord : Rel} (ha : ∀ i j, av i j → NotBefore ex τ i j) (ho : ∀ i j, ord i j → ex.hb i j)
    {i j : Nat} (hx : ex.waw av ord i j) : Later ex τ i j := by
  obtain ⟨_, ⟨_, ⟨rfl, _⟩, _, h1, _, h2, h3⟩, ⟨rfl, _⟩⟩ := hx
  exact ((h.rcpo h1.1).trans (ha _ _ h2)).later (h.later_hb (ho _ _ h3))

theorem raw_ {av ord vis : Rel} (ha : ∀ i j, av i j → NotBefore ex τ i j)
    (ho : ∀ i j, ord i j → ex.hb i j) (hv : ∀ i j, vis i j → NotBefore ex τ i j) {i j : Nat}
    (hx : ex.raw av ord vis i j) : Later ex τ i j := by
  obtain ⟨_, ⟨_, ⟨rfl, _⟩, _, h1, _, h2, h3⟩, _, h4, _, h5, ⟨rfl, _⟩⟩ := hx
  exact (((h.rcpo h1.1).trans (ha _ _ h2)).later (h.later_hb (ho _ _ h3))).notBefore
    ((hv _ _ h4).trans (h.rcpo h5.1))

/-- Location order goes forward in time. -/
theorem locord_lt {i j : Nat} (hl : ex.locord i j) : τ i < τ j := by
  obtain ⟨hs, hl⟩ := hl
  refine Later.of_access (ex := ex) ?_ (sloc_rw hs).1
  have both : ∀ {s : Rel} (i j : Nat), (ex.hb ∩ s) i j → ex.hb i j := fun _ _ hx => hx.1
  rcases hl with ((((hl | hl) | hl) | hl) | hl) | hl
  · exact h.later_hb hl.1.1
  · obtain ⟨_, ⟨rfl, _⟩, _, hl, ⟨rfl, _⟩⟩ := hl; exact h.later_hb hl
  · obtain ⟨_, ⟨rfl, _⟩, _, hl, ⟨rfl, _⟩⟩ := hl
    exact h.later_ssw hl
  · obtain ⟨-, hl⟩ := hl
    rcases hl with ((((((hl | hl) | hl) | hl) | hl) | hl) | hl) | hl
    · exact h.waw_ avsg_ both hl
    · exact h.raw_ avsg_ both vissg_ hl
    · exact h.waw_ h.avwg_ both hl
    · exact h.raw_ h.avwg_ both h.viswg_ hl
    · exact h.waw_ h.avqf_ both hl
    · exact h.raw_ h.avqf_ both h.visqf_ hl
    · exact h.waw_ h.avsh_ (fun _ _ => id) hl
    · exact h.raw_ h.avsh_ (fun _ _ => id) h.vissh_ hl
  · obtain ⟨_, ⟨rfl, _⟩, _, ⟨h1, _⟩, _, ⟨rfl, _⟩, _, h2, ⟨rfl, _⟩⟩ := hl
    exact (h.later_hb h1).trans (h.later_hb h2)
  · obtain ⟨_, ⟨rfl, _⟩, _, ⟨h1, _⟩, _, ⟨rfl, _⟩, _, h2, _, ⟨rfl, _⟩, _, ⟨h3, _⟩, ⟨rfl, _⟩⟩ := hl
    exact ((h.later_hb h1).trans (h.later_hb h2)).trans (h.later_hb h3)

theorem no_asmo {i j : Nat} (ha : ex.asmo i j) : False := h.noAtomic i ha.2.1.1.2.1

/-- **An execution explained by a time order is consistent.** -/
theorem consistent (hwf : ex.WellFormed) : VulkanConsistent ex := by
  refine ⟨hwf, fun c => ?_, fun c => ?_, fun r _ hA => absurd hA (h.noAtomic r)⟩
  · -- every edge goes forward in time
    have edge : ∀ i j, (ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c) i j → τ i < τ j := by
      rintro i j (((hx | hx) | hx) | hx)
      · exact h.locord_lt hx.1
      · exact (h.rf c i j hx).1
      · obtain ⟨(⟨w, h1, h2, h3⟩ | ⟨w, _, h2⟩) | ⟨h1, h2⟩, _⟩ := hx
        · rcases (h.rf c w i h1).2 j h2.2 h3.2.2 with hx | hx
          · have := h.locord_lt h3.1; omega
          · exact hx
        · exact (h.no_asmo h2.1).elim
        · exact h.init c i h1 j h2.1 h2.2
      · exact (h.no_asmo hx.1).elim
    intro i hi
    have : ∀ {a b}, ((ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c) ⁺ʳ) a b → τ a < τ b := by
      intro a b hab
      induction hab with
      | single h1 => exact edge _ _ h1
      | tail _ h1 ih => exact Nat.lt_trans ih (edge _ _ h1)
    exact Nat.lt_irrefl _ (this hi)
  · rintro w _ ⟨⟨r, hrf, ⟨rfl, _⟩⟩, x, ⟨_, ⟨rfl, _⟩, h1⟩, h2⟩
    -- `x` is a write between the source and the read
    have hx : ex.W x ∧ τ x < τ r := by
      have aux : ∀ {a b}, ((⟦ex.W⟧ ⨾ ex.at_ ex.locord c) ⁺ʳ) a b → ex.W a ∧ τ a < τ b := by
        intro a b hab
        induction hab with
        | single hs => obtain ⟨_, ⟨rfl, hw⟩, hl⟩ := hs; exact ⟨hw, h.locord_lt hl.1⟩
        | tail _ hs ih =>
          obtain ⟨_, ⟨rfl, _⟩, hl⟩ := hs
          exact ⟨ih.1, Nat.lt_trans ih.2 (h.locord_lt hl.1)⟩
      exact aux h2
    have h3 := h.locord_lt h1.1
    rcases (h.rf c w r hrf).2 x hx.1 h1.2.2 with h4 | h4
    · omega
    · have := hx.2; omega

end Timed

/-- An execution without atomics that a time order explains satisfies the Vulkan memory model. -/
theorem timed_consistent (hwf : ex.WellFormed) (h : Timed ex τ) : VulkanConsistent ex := h.consistent hwf

/-- The conditions on barriers and on program order in `WellFormed` follow from a time order too. -/
theorem Timed.consistent_of (hT : Timed ex τ) (eids : ∀ i, i < ex.size → (ex.ev i).eid = i)
    (order : ∀ i j, i < ex.size → j < ex.size → (ex.ev i).thread = (ex.ev j).thread → i ≠ j →
      (ex.ev i).poIndex < (ex.ev j).poIndex ∨ (ex.ev j).poIndex < (ex.ev i).poIndex)
    (sem : ∀ i, i < ex.size → semanticsOk (ex.ev i) = true) (acc : ∀ i, i < ex.size → accessOk (ex.ev i) = true)
    (hbar : ∀ i j, ex.scbarinst i j → (ex.ev i).memScope = (ex.ev j).memScope ∧ (ex.ev i).memSem = (ex.ev j).memSem)
    (rfSize : ex.rf.length = ex.size) (rfRow : ∀ r, r < ex.size → (ex.rf.getD r []).length = (ex.ev r).readWidth)
    (rfSource : ∀ r, r < ex.size → ∀ k, k < (ex.ev r).readWidth → ex.srcOk r k (ex.src r k) = true)
    (coNodup : ex.co.Nodup) (coWrites : ∀ w ∈ ex.co, ex.W w)
    (coTotal : ∀ w, w < ex.size → (ex.ev w).isW = true → w ∈ ex.co) : VulkanConsistent ex := by
  have hbk : ∀ i j, ex.scbarinst i j → (ex.ev i).isBarrier = true ∧ (ex.ev j).isBarrier = true := by
    intro i j hb
    have hs := hb.2.2
    unfold sameBarrier cbarKey at hs
    unfold MemEvent.isBarrier
    cases h1 : (ex.ev i).kind <;> cases h2 : (ex.ev j).kind <;> simp_all
  -- barrier participants agree on every set defined from scope and semantics
  have agree : ∀ {P : MemEvent → Bool}, (∀ e f : MemEvent, e.isBarrier = true → f.isBarrier = true →
      e.memScope = f.memScope → e.memSem = f.memSem → P e = P f) →
      Rel.Empty (ex.scbarinst ⨾ ⟦ex.isel fun i => P (ex.ev i)⟧ \
        ((ex.isel fun i => P (ex.ev i)) ×ˢ (ex.isel fun i => P (ex.ev i)))) := by
    rintro P hP i j ⟨⟨_, hb, ⟨rfl, hj⟩⟩, hn⟩
    have h1 := hbar _ _ hb
    have h2 := hbk _ _ hb
    exact hn ⟨⟨hb.1, (hP _ _ h2.1 h2.2 h1.1 h1.2).trans hj.2⟩, hj⟩
  have syncEq : ∀ e f : MemEvent, e.isBarrier = true → f.isBarrier = true → e.memSem = f.memSem →
      e.isACQ = f.isACQ ∧ e.isREL = f.isREL := by
    intro e f h1 h2 h3
    have acc : ∀ {e : MemEvent}, e.isBarrier = true → e.isR = false ∧ e.isW = false := by
      intro e h; unfold MemEvent.isBarrier at h; unfold MemEvent.isR MemEvent.isW
      cases hk : e.kind <;> simp_all
    simp [MemEvent.isACQ, MemEvent.isREL, MemEvent.isF, h1, h2, h3, acc h1, acc h2]
  refine timed_consistent ?_ hT
  exact {
    eids, rfSize, rfRow, rfSource, coNodup, coWrites, coTotal
    semantics := sem
    accesses := acc
    poTotal := by
      rintro i j ⟨⟨hs, hne⟩, hn⟩
      have hs' := sthd_iff.1 hs
      apply hn
      rcases order i j hs'.1 hs'.2.1 hs'.2.2 hne with hx | hx
      · exact .inl (po_iff.2 ⟨hs'.1, hs'.2.1, hs'.2.2, hx⟩)
      · exact .inr (po_iff.2 ⟨hs'.2.1, hs'.1, hs'.2.2.symm, hx⟩)
    barrierOncePerThread := by
      rintro i j ⟨hb, hx | hx⟩
      · have h1 := hT.po _ _ hx; have h2 := hT.bar _ _ hb; omega
      · have h1 := hT.po _ _ hx; have h2 := hT.bar _ _ hb; omega
    barrierOrder := by
      rintro i j ⟨⟨a, h1, b, h2, h3⟩, h4⟩
      have := hT.po _ _ h1; have := hT.bar _ _ h2; have := hT.po _ _ h3; have := hT.bar _ _ h4
      omega
    barrierScope := fun s _ => agree (P := fun e => e.memScope == s) fun e f _ _ h _ => by simp [h]
    barrierAcq := agree (P := MemEvent.isACQ) fun e f h1 h2 _ h => (syncEq e f h1 h2 h).1
    barrierRel := agree (P := MemEvent.isREL) fun e f h1 h2 _ h => (syncEq e f h1 h2 h).2
    barrierSem := fun c _ => agree (P := fun e => e.isSync && [c].all fun c => e.memSem.has c.flag)
      fun e f h1 h2 _ h => by simp [MemEvent.isSync, syncEq e f h1 h2 h, h]
    asmoTrans := by rintro i j ⟨⟨_, h1, _⟩, _⟩; exact hT.no_asmo h1 }

/-! ## A check by pairs of events -/

/-- Sources of the bytes read, paired with the reads. -/
def readsOf (ex : Exec) : List (MemEvent × List (Option Nat)) := ex.events.toList.zip ex.rf

/-- Conditions on one event and what it reads from. -/
def eventOk (ex : Exec) (e : MemEvent) (row : List (Option Nat)) : Bool :=
  semanticsOk e && accessOk e && !e.isA && row.length == e.readWidth &&
    (List.range e.readWidth).all fun k => match row.getD k none with
      | none => false
      | some w => ex.srcOk e.eid k (some w)

/-- Conditions on two events: program order is total and goes forward in time; the participants of a barrier
are simultaneous and have the same operands. -/
def pairOk (t : MemEvent → Nat) (e f : MemEvent) : Bool :=
  (e.thread != f.thread || Nat.beq e.eid f.eid ||
    (Nat.blt e.poIndex f.poIndex && Nat.blt (t e) (t f)) || (Nat.blt f.poIndex e.poIndex && Nat.blt (t f) (t e))) &&
  (!sameBarrier e f || (Nat.beq (t e) (t f) && e.memScope == f.memScope && e.memSem == f.memSem))

/-- No write overlapping the read comes between it and its sources. -/
def freshOk (ex : Exec) (t : MemEvent → Nat) (e : MemEvent) (row : List (Option Nat)) (f : MemEvent) : Bool :=
  !(e.isR && f.isW && f.overlaps ex.layout e) || row.all fun
    | none => false
    | some w => Nat.blt (t (ex.ev w)) (t e) && (Nat.ble (t f) (t (ex.ev w)) || Nat.blt (t e) (t f))

def timedOk (ex : Exec) (t : MemEvent → Nat) : Bool :=
  let l := ex.events.toList
  Nat.beq ex.rf.length l.length && ex.co.Nodup &&
  ((List.range l.length).zip l).all (fun p => Nat.beq p.2.eid p.1 && (!p.2.isW || ex.co.contains p.1)) &&
  ex.co.all (fun w => Nat.blt w l.length && (ex.ev w).isW) &&
  (readsOf ex).all (fun p => eventOk ex p.1 p.2 && l.all fun f => pairOk t p.1 f && freshOk ex t p.1 p.2 f) &&
  ex.ssw.all fun p => Nat.blt (t (ex.ev p.1)) (t (ex.ev p.2))

/-- A successful check gives a consistent execution. -/
theorem timedOk_consistent {t : MemEvent → Nat} (h : timedOk ex t = true) : VulkanConsistent ex := by
  simp only [timedOk, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt,
    Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hrf, hco⟩, hid⟩, hcw⟩, hall⟩, hssw⟩ := h
  have hsize : ex.events.toList.length = ex.size := by simp [Memory.Exec.size]
  have hev : ∀ i, i < ex.size → ex.events.toList[i]? = some (ex.ev i) := by
    intro i hi
    have hi' : i < ex.events.size := hi
    simp [Memory.Exec.ev, hi']
  have hmem : ∀ i, i < ex.size → ex.ev i ∈ ex.events.toList := fun i hi => List.mem_of_getElem? (hev i hi)
  have hid' : ∀ i, i < ex.size → (ex.ev i).eid = i ∧ ((ex.ev i).isW = true → i ∈ ex.co) := by
    intro i hi
    have := hid (i, ex.ev i) (List.mem_of_getElem? (i := i) (by
      rw [List.getElem?_zip_eq_some]; exact ⟨by simp [hsize, hi], hev i hi⟩))
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
    exact ⟨this.1, fun hw => this.2.resolve_left (by simp [hw])⟩
  have hrow : ∀ i, i < ex.size → (ex.ev i, ex.rf.getD i []) ∈ readsOf ex := by
    intro i hi
    refine List.mem_of_getElem? (i := i) ?_
    unfold readsOf
    rw [List.getElem?_zip_eq_some]
    exact ⟨hev i hi, by simp [List.getD_eq_getElem?_getD, show i < ex.rf.length by omega]⟩
  have he : ∀ i, i < ex.size → eventOk ex (ex.ev i) (ex.rf.getD i []) = true := fun i hi => (hall _ (hrow i hi)).1
  have hp : ∀ i j, i < ex.size → j < ex.size → pairOk t (ex.ev i) (ex.ev j) = true := fun i j hi hj =>
    ((hall _ (hrow i hi)).2 _ (hmem j hj)).1
  have hf : ∀ i j, i < ex.size → j < ex.size → freshOk ex t (ex.ev i) (ex.rf.getD i []) (ex.ev j) = true :=
    fun i j hi hj => ((hall _ (hrow i hi)).2 _ (hmem j hj)).2
  -- the parts of the pairwise condition
  have hpo : ∀ i j, i < ex.size → j < ex.size → (ex.ev i).thread = (ex.ev j).thread → i ≠ j →
      ((ex.ev i).poIndex < (ex.ev j).poIndex ∧ t (ex.ev i) < t (ex.ev j)) ∨
      ((ex.ev j).poIndex < (ex.ev i).poIndex ∧ t (ex.ev j) < t (ex.ev i)) := by
    intro i j hi hj ht hne
    have := hp i j hi hj
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, ht, not_true_eq_false, false_or,
      Nat.beq_eq, (hid' i hi).1, (hid' j hj).1, hne, Nat.blt, Nat.ble_eq] at this
    exact this.1
  have hbar : ∀ i j, ex.scbarinst i j → t (ex.ev i) = t (ex.ev j) ∧ (ex.ev i).memScope = (ex.ev j).memScope ∧
      (ex.ev i).memSem = (ex.ev j).memSem := by
    intro i j hb
    have := hp i j hb.1 hb.2.1
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hb.2.2, false_or,
      Nat.beq_eq, beq_iff_eq, Bool.true_eq_false] at this
    exact ⟨this.2.1.1, this.2.1.2, this.2.2⟩
  have hna : ∀ i, ¬ ex.A i := by
    intro i hA
    have := he i hA.1
    simp only [eventOk, Bool.and_eq_true, Bool.not_eq_true'] at this
    have h1 : (ex.ev i).isA = true := hA.2
    rw [this.1.1.2] at h1; cases h1
  have hsrc : ∀ r k, r < ex.size → k < (ex.ev r).readWidth → ∃ w, ex.src r k = some w ∧
      ex.srcOk r k (some w) = true := by
    intro r k hr hk
    have := he r hr
    simp only [eventOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
    have h1 := this.2 k hk
    split at h1
    · cases h1
    · rename_i w hw
      exact ⟨w, hw, by rw [(hid' r hr).1] at h1; exact h1⟩
  have hT : Timed ex fun i => t (ex.ev i) := by
    refine ⟨hna, fun i j h => ?_, fun i j h => (hbar i j h).1, fun i j h => ?_, fun c w r h => ?_,
      fun c r h => ?_⟩
    · have h' := po_iff.1 h
      have hne : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ h'.2.2.2
      rcases hpo i j h'.1 h'.2.1 h'.2.2.1 hne with hx | hx
      · exact hx.2
      · have := h'.2.2.2; omega
    · have h' := h.2.2
      simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h'
      obtain ⟨p, h1, rfl, rfl⟩ := h'
      exact hssw p h1
    · have h' := h.2.2
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      obtain ⟨⟨hR, htr⟩, hs⟩ := h'
      have hr := h.2.1
      have hin : some w ∈ ex.rf.getD r [] := by
        unfold src at hs
        rw [List.getD_eq_getElem?_getD] at hs
        cases hg : (ex.rf.getD r [])[(ex.ev r).offset ex.layout c]? with
        | none => rw [hg] at hs; cases hs
        | some a => rw [hg] at hs; simp only [Option.getD_some] at hs; exact hs ▸ List.mem_of_getElem? hg
      have key : ∀ w', ex.W w' → ex.touch c w' → t (ex.ev w) < t (ex.ev r) ∧
          (t (ex.ev w') ≤ t (ex.ev w) ∨ t (ex.ev r) < t (ex.ev w')) := by
        intro w' hW ht
        have hov : (ex.ev w').overlaps ex.layout (ex.ev r) = true := overlaps_iff.2 ⟨c, ht.2, htr⟩
        have hW' : (ex.ev w').isW = true := hW.2
        have := hf r w' hr hW.1
        simp only [freshOk, hR, hW', hov, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at this
        have := this _ hin
        simpa [Nat.blt, Nat.succ_le_iff] using this
      obtain ⟨hWw, htw⟩ : ex.W w ∧ ex.touch c w := by
        have hk : (ex.ev r).offset ex.layout c < (ex.ev r).readWidth := by
          have ht' := touches_iff.1 htr
          simp only [MemEvent.offset, MemEvent.readWidth, hR, ite_true]; omega
        obtain ⟨w₂, h1, h2⟩ := hsrc r _ hr hk
        rw [hs] at h1; cases h1
        have hcell : (ex.ev r).cell ex.layout ((ex.ev r).offset ex.layout c) = c := by
          obtain ⟨-, h2, h3, h5, -⟩ := touches_iff.1 htr
          obtain ⟨hm, al, ad⟩ := c
          simp only at h2 h3 h5
          subst h2 h3
          simp only [MemEvent.cell, MemEvent.offset, Cell.mk.injEq, true_and]
          omega
        simp only [srcOk, hcell, Bool.and_eq_true] at h2
        exact ⟨⟨h.1, h2.1.1.2⟩, h.1, h2.1.2⟩
      exact ⟨(key w hWw htw).1, fun w' h1 h2 => (key w' h1 h2).2⟩
    · exfalso
      have h' := h.2
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      obtain ⟨⟨hR, htr⟩, hs⟩ := h'
      have hk : (ex.ev r).offset ex.layout c < (ex.ev r).readWidth := by
        have ht' := touches_iff.1 htr
        simp only [MemEvent.offset, MemEvent.readWidth, hR, ite_true]; omega
      obtain ⟨w₂, h1, -⟩ := hsrc r _ h.1 hk
      rw [hs] at h1; cases h1
  exact hT.consistent_of (fun i hi => (hid' i hi).1)
    (fun i j hi hj ht hne => (hpo i j hi hj ht hne).imp And.left And.left)
    (fun i hi => by have := he i hi; simp only [eventOk, Bool.and_eq_true] at this; exact this.1.1.1.1)
    (fun i hi => by have := he i hi; simp only [eventOk, Bool.and_eq_true] at this; exact this.1.1.1.2)
    (fun i j hb => (hbar i j hb).2) (by rw [hrf, hsize])
    (fun r hr => by have := he r hr; simp only [eventOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2)
    (fun r hr k hk => by obtain ⟨w, h1, h2⟩ := hsrc r k hr hk; rw [h1]; exact h2)
    hco (fun w hw => ⟨hsize ▸ (hcw w hw).1, (hcw w hw).2⟩) (fun w hw hW => (hid' w hw).2 hW)

#leanspv_verify_axioms timed_consistent
#leanspv_verify_axioms Timed.consistent_of
#leanspv_verify_axioms timedOk_consistent

end LeanSpv.Vulkan
