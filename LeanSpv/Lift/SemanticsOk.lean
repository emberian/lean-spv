import LeanSpv.Binary.TypeRules
import LeanSpv.Lift.LiftModule
import LeanSpv.Memory.VulkanModel

/-!
# Validated memory semantics are those of the memory model (`LeanSpv.Lift.SemanticsOk`)

An event whose raw semantics break `semanticsOk` belongs to no consistent execution, so a validator that lets one pass
makes every theorem about consistent executions empty for the binary. `atomic_semantics_ok` and `barrier_semantics_ok` say
that this does not happen: the scope and mask that the typing rules accept, as the lifter reads them, give well-formed
events.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Memory LeanSpv.Binary

/-- The four memory scopes that synchronize. -/
theorem sync_scope {n : Nat} (h : n ∈ [1, 2, 3, 5]) : ∃ s, Scope.ofWord? (.ofNat n) = some s ∧
    (s == .subgroup || s == .workgroup || s == .queueFamily || s == .device) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

theorem has_iff {n f : Nat} (hn : n < 2 ^ 32) (hf : f < 2 ^ 32) :
    MemSemMask.has ⟨.ofNat n⟩ ⟨.ofNat f⟩ = decide (n &&& f ≠ 0) := by
  have h : (UInt32.ofNat n &&& UInt32.ofNat f).toNat = n &&& f := by
    rw [UInt32.toNat_and, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hf]
  unfold MemSemMask.has
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, ← UInt32.toNat_inj, h, UInt32.toNat_zero]

/-- A bit of the mask `f` in `n` is a bit of `n &&& f`. -/
theorem and_sub {n f g : Nat} (h : g &&& f = g) : n &&& g = (n &&& f) &&& g := by
  rw [Nat.and_assoc, Nat.and_comm f g, h]

/-- An atomic event with semantics `m` and scope `s`. -/
def atomicEvent (k : EventKind) (s : Scope) (m : MemSemMask) : MemEvent := ⟨0, default, 0, k, s, m, false⟩

section
variable {n : Nat} (hn : n < 2 ^ 32)
include hn

/-- What the rules ask of a mask, in terms of its flags. -/
theorem flags (hv : AvVisOrdered n) (hc : n &&& 0x1e ≠ 0 → n &&& 0x1940 ≠ 0) (ho : n &&& 0x1e ∈ [0, 2, 4, 8]) :
    let m : MemSemMask := ⟨.ofNat n⟩
    (m.hasAv = true → m.hasRel = true) ∧ (m.hasVis = true → m.hasAcq = true) ∧
      ((m.hasAcq || m.hasRel) = true → (SemClass.all.any fun c => m.has c.flag) = true) ∧
      (m.hasAcq = decide (n &&& 0x1e = 2 ∨ n &&& 0x1e = 8)) ∧ (m.hasRel = decide (n &&& 0x1e = 4 ∨ n &&& 0x1e = 8)) := by
  have H : ∀ f, f < 2 ^ 32 → MemSemMask.has ⟨.ofNat n⟩ ⟨.ofNat f⟩ = decide (n &&& f ≠ 0) := fun f hf => has_iff hn hf
  have a2 : n &&& 2 = (n &&& 0x1e) &&& 2 := and_sub (by decide)
  have a4 : n &&& 4 = (n &&& 0x1e) &&& 4 := and_sub (by decide)
  have a8 : n &&& 8 = (n &&& 0x1e) &&& 8 := and_sub (by decide)
  have a16 : n &&& 16 = (n &&& 0x1e) &&& 16 := and_sub (by decide)
  have aa : n &&& 0xa = (n &&& 0x1e) &&& 0xa := and_sub (by decide)
  have ac : n &&& 0xc = (n &&& 0x1e) &&& 0xc := and_sub (by decide)
  have acq : MemSemMask.hasAcq ⟨.ofNat n⟩ = (decide (n &&& 2 ≠ 0) || decide (n &&& 8 ≠ 0) || decide (n &&& 16 ≠ 0)) := by
    unfold MemSemMask.hasAcq; rw [← H 2 (by decide), ← H 8 (by decide), ← H 16 (by decide)]; rfl
  have rel : MemSemMask.hasRel ⟨.ofNat n⟩ = (decide (n &&& 4 ≠ 0) || decide (n &&& 8 ≠ 0) || decide (n &&& 16 ≠ 0)) := by
    unfold MemSemMask.hasRel; rw [← H 4 (by decide), ← H 8 (by decide), ← H 16 (by decide)]; rfl
  have av : MemSemMask.hasAv ⟨.ofNat n⟩ = decide (n &&& 0x2000 ≠ 0) := H 0x2000 (by decide)
  have vis : MemSemMask.hasVis ⟨.ofNat n⟩ = decide (n &&& 0x4000 ≠ 0) := H 0x4000 (by decide)
  have cls : (SemClass.all.any fun c => MemSemMask.has ⟨.ofNat n⟩ c.flag) = false → n &&& 0x1940 = 0 := by
    intro h
    simp only [List.any_eq_false, Bool.not_eq_true] at h
    have z : ∀ f, f < 2 ^ 32 → (∃ c : SemClass, c.flag = ⟨.ofNat f⟩) → n &&& f = 0 := by
      rintro f hf ⟨c, hc⟩
      have := h c (SemClass.mem_all c)
      rw [hc, H f hf] at this
      simpa using this
    have e : (0x1940 : Nat) = 0x40 ||| (0x100 ||| (0x800 ||| 0x1000)) := by decide
    rw [e, Nat.and_or_distrib_left, Nat.and_or_distrib_left, Nat.and_or_distrib_left, z 0x40 (by decide) ⟨.uniform, rfl⟩,
      z 0x100 (by decide) ⟨.workgroup, rfl⟩, z 0x800 (by decide) ⟨.image, rfl⟩, z 0x1000 (by decide) ⟨.output, rfl⟩]
    rfl
  obtain ⟨v1, v2⟩ := hv
  rw [ac] at v1
  rw [aa] at v2
  rw [a2, a8, a16] at acq
  rw [a4, a8, a16] at rel
  simp only [acq, rel, av, vis]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  refine ⟨?_, ?_, fun h => ?_, ?_, ?_⟩
  · intro h; have := v1 (by simpa using h); rcases ho with h | h | h | h <;> rw [h] at this ⊢ <;> revert this <;> decide
  · intro h; have := v2 (by simpa using h); rcases ho with h | h | h | h <;> rw [h] at this ⊢ <;> revert this <;> decide
  · cases hx : SemClass.all.any fun c => MemSemMask.has ⟨.ofNat n⟩ c.flag
    · exfalso
      refine hc (fun h0 => ?_) (cls hx)
      rw [h0] at h; revert h; decide
    · rfl
  · rcases ho with h | h | h | h <;> rw [h] <;> decide
  · rcases ho with h | h | h | h <;> rw [h] <;> decide

/-- **Atomic events of a validated binary are well-formed**: with a scope and semantics that the typing rules accept,
`banned` being what they ban for a load (`0xc`), a store (`0xa`) or a read-modify-write (0). -/
theorem atomic_semantics_ok {banned : Nat} {s : Scope}
    (hs : (s == .subgroup || s == .workgroup || s == .queueFamily || s == .device) = true)
    (h : n &&& 0x1e ∈ [0, 2, 4, 8] ∧ n &&& 0x1e &&& banned = 0 ∧ (n &&& 0x1e ≠ 0 → n &&& 0x1940 ≠ 0) ∧ AvVisOrdered n)
    {k : EventKind} (hk : (∃ l w v, k = .read l w v true ∧ banned = 0xc) ∨ (∃ l w v, k = .write l w v true ∧ banned = 0xa) ∨
      ∃ l w v v', k = .rmw l w v v') : semanticsOk (atomicEvent k s (ModuleTable.sem.effective ⟨.ofNat n⟩)) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨f1, f2, f3, f4, f5⟩ := flags hn h4 h3 h1
  have none_ : ∀ c : SemClass, MemSemMask.none.has c.flag = false := fun c => by cases c <;> decide
  generalize hm : (⟨.ofNat n⟩ : MemSemMask) = m at f1 f2 f3 f4 f5
  unfold ModuleTable.sem.effective
  -- what the banned orderings mean for the flags
  have ban : (banned = 0xc → m.hasRel = false) ∧ (banned = 0xa → m.hasAcq = false) := by
    constructor <;> rintro rfl <;> simp only [f4, f5]
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h | h <;> rw [h] at h2 ⊢ <;> revert h2 <;> decide
  cases ha : m.hasAcq <;> cases hl : m.hasRel
  · simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    rcases hk with ⟨l, w, v, rfl, -⟩ | ⟨l, w, v, rfl, -⟩ | ⟨l, w, v, v', rfl⟩ <;>
      simp [semanticsOk, atomicEvent, MemEvent.isR, MemEvent.isW, MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync,
        MemEvent.isACQ, MemEvent.isREL, none_, show MemSemMask.none.hasAcq = false by decide,
        show MemSemMask.none.hasRel = false by decide, show MemSemMask.none.hasAv = false by decide,
        show MemSemMask.none.hasVis = false by decide] <;> simpa using hs
  all_goals
    have hc := f3 (by rw [ha, hl]; rfl)
    have hav : m.hasAv = true → m.hasRel = true := f1
    have hvis : m.hasVis = true → m.hasAcq = true := f2
    rw [ha] at hvis; rw [hl] at hav
    simp only [Bool.or_true, Bool.true_or, ite_true]
    rcases hk with ⟨l, w, v, rfl, hb⟩ | ⟨l, w, v, rfl, hb⟩ | ⟨l, w, v, v', rfl⟩
    · have := ban.1 hb; rw [hl] at this
      first
        | exact absurd this (by decide)
        | (cases hx : m.hasAv <;> cases hy : m.hasVis <;> simp_all [semanticsOk, atomicEvent, MemEvent.isR, MemEvent.isW,
            MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync, MemEvent.isACQ, MemEvent.isREL])
    · have := ban.2 hb; rw [ha] at this
      first
        | exact absurd this (by decide)
        | (cases hx : m.hasAv <;> cases hy : m.hasVis <;> simp_all [semanticsOk, atomicEvent, MemEvent.isR, MemEvent.isW,
            MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync, MemEvent.isACQ, MemEvent.isREL])
    · cases hx : m.hasAv <;> cases hy : m.hasVis <;> simp_all [semanticsOk, atomicEvent, MemEvent.isR, MemEvent.isW,
        MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync, MemEvent.isACQ, MemEvent.isREL]

/-- **Barrier events of a validated binary are well-formed.** -/
theorem barrier_semantics_ok {s : Scope}
    (hs : (s == .subgroup || s == .workgroup || s == .queueFamily || s == .device) = true)
    (h : n &&& 0x1e ∈ [2, 4, 8] ∧ n &&& 0x1940 ≠ 0 ∧ AvVisOrdered n ∨ n = 0) (d : Nat) (x : Scope) :
    semanticsOk (atomicEvent (.controlBarrier d x) s (ModuleTable.sem.effective ⟨.ofNat n⟩)) = true ∧
      (n ≠ 0 → semanticsOk (atomicEvent .memoryBarrier s (ModuleTable.sem.effective ⟨.ofNat n⟩)) = true) := by
  rcases h with ⟨h1, h2, h3⟩ | rfl
  · have ho : n &&& 0x1e ∈ [0, 2, 4, 8] := List.mem_cons_of_mem _ h1
    obtain ⟨f1, f2, f3, f4, f5⟩ := flags hn h3 (fun _ => h2) ho
    generalize (⟨.ofNat n⟩ : MemSemMask) = m at f1 f2 f3 f4 f5
    have hor : (m.hasAcq || m.hasRel) = true := by
      rw [f4, f5]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h <;> rw [h] <;> decide
    have hc := f3 hor
    unfold ModuleTable.sem.effective
    simp only [hor, ite_true]
    cases ha : m.hasAcq <;> cases hl : m.hasRel <;> cases hx : m.hasAv <;> cases hy : m.hasVis <;>
      simp_all [semanticsOk, atomicEvent, MemEvent.isR, MemEvent.isW, MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync,
        MemEvent.isACQ, MemEvent.isREL, MemEvent.isF]
  · refine ⟨?_, fun h => absurd rfl h⟩
    have none_ : ∀ c : SemClass, MemSemMask.none.has c.flag = false := fun c => by cases c <;> decide
    rw [show ModuleTable.sem.effective ⟨.ofNat 0⟩ = MemSemMask.none by decide]
    simp [semanticsOk, atomicEvent, MemEvent.isR, MemEvent.isW, MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync,
      MemEvent.isACQ, MemEvent.isREL, none_, show MemSemMask.none.hasAcq = false by decide,
      show MemSemMask.none.hasRel = false by decide, show MemSemMask.none.hasAv = false by decide,
      show MemSemMask.none.hasVis = false by decide]
    simpa using hs

end

#leanspv_verify_axioms atomic_semantics_ok
#leanspv_verify_axioms barrier_semantics_ok

end LeanSpv.Lift
