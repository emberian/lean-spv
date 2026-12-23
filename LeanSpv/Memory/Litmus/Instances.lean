import LeanSpv.Memory.DrfTheorems
import LeanSpv.Memory.Litmus.Notation

/-!
# The general theorems on concrete executions

The hypotheses of the theorems in `LeanSpv.Memory.DrfTheorems` hold of ordinary kernels, and their
conclusions cover outcomes the search cannot enumerate, such as a load of an arbitrary value.
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core Exec

/-! ## Two epochs of `shared` memory -/

/-- Each of two invocations writes its own word; after `barrier()` each reads the other's, as `a` and
`b`. -/
def swapWords (a b : UInt64) := [
  (P 0 0, [st .workgroup (sc1 0) one (av := true), cbar 0 .workgroup (acqRel ||| semsc1),
    ld .workgroup (sc1 4) a (vis := true)]),
  (P 1 0, [st .workgroup (sc1 4) two (av := true), cbar 0 .workgroup (acqRel ||| semsc1),
    ld .workgroup (sc1 0) b (vis := true)])]

/-- The execution for any witness. -/
def swap (a b : UInt64) (rf : List (List (Option Nat))) (co : List Nat) : Exec :=
  (run (swapWords a b)).withWitness rf co

/-- The epoch of each event. -/
def swapEpoch : Nat → Nat
  | 2 | 5 => 1
  | _ => 0

section
variable {a b : UInt64} {rf : List (List (Option Nat))} {co : List Nat}

/-- Is this a control barrier? -/
def isBarrierKind : EventKind → Bool
  | .controlBarrier .. => true
  | _ => false

theorem lt6 {i : Nat} (h : i < (swap a b rf co).size) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  have : i < 6 := h
  omega

theorem swap_epochs : BarrierEpochs (swap a b rf co) 1 swapEpoch where
  sameWorkgroup i j hi hj := by
    obtain ⟨hi, -⟩ := hi; obtain ⟨hj, -⟩ := hj
    refine ⟨hi, hj, ?_⟩
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases lt6 hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  participates i hi k hk := by
    obtain rfl : k = 0 := by omega
    obtain ⟨hi, -⟩ := hi
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, ⟨hi, (by decide : 1 < 6), rfl⟩, rfl⟩
    · exact ⟨1, ⟨hi, (by decide : 1 < 6), rfl⟩, rfl⟩
    · exact ⟨1, ⟨hi, (by decide : 1 < 6), rfl⟩, rfl⟩
    · exact ⟨4, ⟨hi, (by decide : 4 < 6), rfl⟩, rfl⟩
    · exact ⟨4, ⟨hi, (by decide : 4 < 6), rfl⟩, rfl⟩
    · exact ⟨4, ⟨hi, (by decide : 4 < 6), rfl⟩, rfl⟩
  ordered i b' k hi hs hk := by
    have hb := hs.2.1
    obtain ⟨hi, ha⟩ := hi
    rw [sthd_iff] at hs
    rw [po_iff]
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases lt6 hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (Bool.false_ne_true ha).elim
      | exact (Bool.false_ne_true (congrArg isBarrierKind hk)).elim
      | exact absurd (congrArg ThreadId.subgroup hs.2.2) (show ¬ (0 : Nat) = 1 by decide)
      | exact absurd (congrArg ThreadId.subgroup hs.2.2) (show ¬ (1 : Nat) = 0 by decide)
      | (obtain rfl : 0 = k := (EventKind.controlBarrier.inj hk).1
         first
         | exact ⟨fun _ => (by decide : 0 < 1), fun _ => ⟨hb, hi, rfl, (by decide : 1 < 2)⟩⟩
         | exact ⟨fun h => absurd h.2.2.2 (show ¬ 1 < 0 by decide), fun h => absurd h (show ¬ 0 < 0 by decide)⟩)
  epoch_le i hi := by
    obtain ⟨hi, -⟩ := hi
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  full i c b' k hc hn hb hk := by
    obtain ⟨hi, hc⟩ := hc
    have hcls : c = .workgroup := by
      rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;>
        first
        | rfl
        | exact (Bool.false_ne_true hc).elim
    subst hcls
    rcases lt6 hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (Bool.false_ne_true (congrArg isBarrierKind hk)).elim
      | exact ⟨hb, ⟨_, rfl⟩, rfl, (by decide : (acqRel ||| semsc1).hasAcq = true),
          (by decide : (acqRel ||| semsc1).hasRel = true),
          (by decide : (acqRel ||| semsc1).has SemClass.workgroup.flag = true)⟩

theorem coherent_av : (true && (false || (flagIf true .makeAvailable).hasAv)) = true := by decide
theorem coherent_vis : (true && (false || (flagIf true .makeVisible).hasVis)) = true := by decide

theorem swap_visible : EpochsVisible (swap a b rf co) where
  av w hw _ := by
    obtain ⟨hi, hw⟩ := hw
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (Bool.false_ne_true hw).elim
      | exact .inl ⟨.inl ⟨hi, coherent_av⟩, .inr ⟨hi, rfl⟩⟩
  vis r hr _ := by
    obtain ⟨hi, hr⟩ := hr
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (Bool.false_ne_true hr).elim
      | exact .inl ⟨.inl ⟨hi, coherent_vis⟩, .inr ⟨hi, rfl⟩⟩

/-- Accesses that share a byte are the write and the read of one word. -/
theorem swap_sloc {i j : Nat} (h : (swap a b rf co).sloc i j) :
    (i = 0 ∨ i = 5) ∧ (j = 0 ∨ j = 5) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3) := by
  obtain ⟨hi, hj, h⟩ := h
  rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases lt6 hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact (Bool.false_ne_true h).elim
    | simp

/-- **Barrier confluence on a concrete kernel, for every loaded value.** Whatever `rf` and `co` are, a
consistent execution loads exactly the words written before the barrier. -/
theorem swap_deterministic (hc : VulkanConsistent (swap a b rf co)) : a = two ∧ b = one := by
  have cell : ∀ {r : Nat} (hr : r = 2 ∨ r = 5) (c : Cell), (swap a b rf co).touch c r →
      SharedCell (swap a b rf co) c .workgroup := by
    intro r hr c ht
    have key : ∀ i, (swap a b rf co).touch c i → (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5) := by
      intro i hi
      have := swap_sloc (sloc_iff.2 ⟨c, ht, hi⟩); omega
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩
    · rcases key i hi with rfl | rfl | rfl | rfl <;> exact ⟨hi.1, rfl⟩
    · rcases key i hi with rfl | rfl | rfl | rfl <;> exact ⟨hi.1, rfl⟩
    · refine ⟨hi.1, hj.1, ?_⟩
      rcases key i hi with rfl | rfl | rfl | rfl <;> rcases key j hj with rfl | rfl | rfl | rfl <;> rfl
  have writes : ∀ w, (swap a b rf co).W w → w = 0 ∨ w = 3 := by
    rintro w ⟨hi, hw⟩
    rcases lt6 hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (Bool.false_ne_true hw).elim
      | simp
  constructor
  · refine barrier_epoch_unique_read_value hc swap_epochs swap_visible (s := .workgroup) (w := 3) (r := 2)
      ⟨(by decide : 3 < 6), rfl⟩ ⟨(by decide : 2 < 6), rfl⟩ rfl (cell (.inl rfl)) (by decide) ?_ ?_
    · intro w' hw' hs _ hne
      have := swap_sloc hs; rcases writes w' hw' with rfl | rfl <;> simp_all
    · intro w' hw' _ h
      rcases writes w' hw' with rfl | rfl <;> exact absurd h (by decide)
  · refine barrier_epoch_unique_read_value hc swap_epochs swap_visible (s := .workgroup) (w := 0) (r := 5)
      ⟨(by decide : 0 < 6), rfl⟩ ⟨(by decide : 5 < 6), rfl⟩ rfl (cell (.inr rfl)) (by decide) ?_ ?_
    · intro w' hw' hs _ hne
      have := swap_sloc hs; rcases writes w' hw' with rfl | rfl <;> simp_all
    · intro w' hw' _ h
      rcases writes w' hw' with rfl | rfl <;> exact absurd h (by decide)

/-- Its footprints are disjoint in each epoch, so it is race-free. -/
theorem swap_raceFree (hwf : (swap a b rf co).WellFormed) : VulkanRaceFree (swap a b rf co) := by
  have acc : ∀ {i j}, (swap a b rf co).sloc i j → i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 := by
    intro i j h; have := swap_sloc h; omega
  refine disjoint_footprint_epoch_raceFree hwf swap_epochs swap_visible (fun i j hs _ => ?_)
    (fun i j hs => ?_) (fun i j hW hj he ht hs => ?_)
  · rcases acc hs with rfl | rfl | rfl | rfl <;>
      rcases acc (sloc_symm hs) with rfl | rfl | rfl | rfl <;>
      exact ⟨⟨hs.1, rfl⟩, ⟨hs.2.1, rfl⟩, .workgroup, ⟨hs.1, rfl⟩, hs.2.1, rfl⟩
  · refine ⟨hs.1, hs.2.1, ?_⟩
    rcases acc hs with rfl | rfl | rfl | rfl <;> rcases acc (sloc_symm hs) with rfl | rfl | rfl | rfl <;>
      rfl
  · rcases swap_sloc hs with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
      first
      | exact ht rfl
      | exact absurd he (by decide)

end

/-- Consistent executions of the kernel exist, so the two theorems above are not vacuous. -/
litmus swap_exists : Allowed (run (swapWords two one) [no, no, frm 3, no, no, frm 0] [0, 3])

/-! ## A work queue -/

/-- Three invocations each take a slot with `atomicAdd(counter, 1)`, returning `a`, `b`, `c`. -/
def takeSlots (a b c : UInt64) := [
  (P 0 0, [rmw .workgroup (sc0 0) a (a + 1)]), (P 1 0, [rmw .workgroup (sc0 0) b (b + 1)]),
  (P 2 0, [rmw .workgroup (sc0 0) c (c + 1)])]

/-- The three increments satisfy the hypotheses of `atomic_rmw_chain_total_unique`. -/
theorem takeSlots_counter {a b c : UInt64} {rf : List (List (Option Nat))} {co : List Nat} :
    AtomicCounter ((run (takeSlots a b c)).withWitness rf co) (· < 3) where
  read m hm := ⟨hm, by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals rfl⟩
  write m hm := ⟨hm, by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals rfl⟩
  only m w _ hw _ := .inl hw.1
  mutord m m' hm hm' hne := by
    have h : ∀ i, i < 3 → i < ((run (takeSlots a b c)).withWitness rf co).size := fun i hi => hi
    refine ⟨⟨⟨⟨⟨h _ hm, h _ hm', ?_⟩, h _ hm, h _ hm', ?_⟩, ⟨h _ hm, ?_⟩, h _ hm', ?_⟩, ?_⟩, hne⟩
    all_goals
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      all_goals
        obtain rfl | rfl | rfl : m' = 0 ∨ m' = 1 ∨ m' = 2 := by omega
        all_goals first
          | rfl
          | exact .inl (.inr ⟨⟨h _ hm, h _ hm', rfl⟩, .inr ⟨h _ hm, rfl⟩, .inr ⟨h _ hm', rfl⟩⟩)

theorem add_one_fits {v : UInt64} (h1 : v.toNat < 2 ^ (8 * 4)) (h2 : (v + 1).toNat < 2 ^ (8 * 4)) :
    (v + 1).toNat = (v.toNat + 1) % 2 ^ (8 * 4) := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl] at *
  omega

/-- **No slot is handed out twice**, whatever values the three increments return. -/
theorem takeSlots_distinct {a b c : UInt64} {rf : List (List (Option Nat))} {co : List Nat}
    (hc : VulkanConsistent ((run (takeSlots a b c)).withWitness rf co)) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨l, hnd, hmem, h⟩ := atomicAdd_tickets hc takeSlots_counter (v₀ := 0)
    (fun m c _ _ => by simp [byteOf, Exec.withWitness, run])
    (fun m c w _ hn hrf => absurd (source_spec hc.wf hrf).1.1 hn) (fun m hm => by
      have hlt := (vals_lt hc.wf (i := m) ⟨hm, by
        obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        all_goals rfl⟩)
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      all_goals exact add_one_fits hlt.1 hlt.2)
  have hlen : l.length = 3 := by
    have hp : l.Perm (List.range 3) := (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun m => by
      rw [hmem, List.mem_range]
    simpa using hp.length_eq
  have := (h fun m hm => by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals rw [hlen]; exact (by decide : (0 : UInt64).toNat + 3 ≤ 2 ^ (8 * 4))).2
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · exact absurd (this 0 1 (by decide) (by decide) he) (by decide)
  · exact absurd (this 0 2 (by decide) (by decide) he) (by decide)
  · exact absurd (this 1 2 (by decide) (by decide) he) (by decide)

litmus takeSlots_exists : Allowed (run (takeSlots 1 0 2) [frm 1, ini, frm 0] [1, 0, 2])

#leanspv_verify_axioms swap_deterministic
#leanspv_verify_axioms swap_raceFree
#leanspv_verify_axioms takeSlots_distinct

end LeanSpv.Memory.Litmus
