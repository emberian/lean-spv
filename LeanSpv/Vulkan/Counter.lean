import LeanSpv.Vulkan.Witness
import LeanSpv.Vulkan.AllReduce
import LeanSpv.Memory.Litmus.Notation

/-!
# An atomic counter that the host initializes (`LeanSpv.Vulkan.Counter`)

`Exec.AtomicCounter` allows writes that come before all of the counter's, because the host writes every descriptor before
the dispatch. Here is a dispatch to which `atomicAdd_tickets` applies: the host sets a counter to 5, and each of three
invocations takes a ticket with `atomicAdd(counter, 1)` and stores it.
-/

namespace LeanSpv.Vulkan.Counter

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec LeanSpv.Vulkan.AllReduce

/-- Registers: 1 the counter, 2 the tickets, 3 the constant 1, 4 the invocation index. -/
def dispatch : Dispatch where
  prog := ⟨[{ label := 100, term := .return_, body := [.atomicRmw 10 1 .iAdd 3 { atomic := true }, .accessChain 11 2 4,
    .store 11 10 plain] }]⟩
  numWg := 1
  sgPerWg := 1
  sgSize := 3
  regs _ _ t := [(1, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (2, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩)),
    (3, .scalar (.u32 1)), (4, .scalar (.u32 (BitVec.ofNat 32 t)))]
  mem := [.ofWords .storageBuffer 0 .u32 [some 5], .ofWords .storageBuffer 1 .u32 [some 0, some 0, some 0]]

/-- The events: 0 the host's write of the counter, 1–3 of the tickets, 4 and 5 host operations; 6–8 the additions, 9–11
the stores; 12 and 13 host operations, 14–17 host reads. -/
def plan : Plan dispatch where
  choices _ _ :=
    let all (a b c : Oracle) : Choice 3 := .collective 0 [(0, a), (1, b), (2, c)]
    [all 0 0 0, all 5 6 7, all 0 0 0, all 0 0 0, all 0 0 0]
  out l := if l.binding = 0 then 8 else .ofNat (5 + l.byteAddr / 4)
  rf := List.replicate 6 [] ++ [from4 0, from4 6, from4 7] ++ List.replicate 5 [] ++ [from4 8, from4 9, from4 10, from4 11]
  co := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11]

theorem plan_allowed : Litmus.Allowed plan.exec := .check (by decide +kernel)

theorem plan_exec : VulkanDispatchExec Lockstep dispatch plan.runs plan.exec :=
  Plan.sound (by decide +kernel) (by decide +kernel) plan_allowed.1

/-- The three additions. -/
def Adds (m : Nat) : Prop := m = 6 ∨ m = 7 ∨ m = 8

/-- **The additions are an `AtomicCounter`**, though the host has written the counter before them. -/
theorem counter : AtomicCounter plan.exec Adds where
  read m hm := by rcases hm with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩
  write m hm := by rcases hm with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩
  mutord m m' hm hm' hne := by
    rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;> first
      | exact absurd rfl hne
      | exact ⟨⟨⟨⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
          by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
          .inl (.inl (.inr ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
            .inr ⟨by decide +kernel, by decide +kernel⟩, .inr ⟨by decide +kernel, by decide +kernel⟩⟩))⟩, hne⟩
  only m w hm hW hs := by
    have key : ∀ m ∈ [6, 7, 8], ∀ w ∈ List.range 18, (plan.exec.ev w).isW = true →
        (plan.exec.ev m).overlaps plan.exec.layout (plan.exec.ev w) = true → w = 0 ∨ w ∈ [6, 7, 8] := by decide +kernel
    have hsize : plan.exec.size = 18 := by decide +kernel
    have hmem : ∀ {m}, Adds m → m ∈ [6, 7, 8] := fun h => by simpa [Adds] using h
    rcases key m (hmem hm) w (List.mem_range.mpr (hsize ▸ hW.1)) hW.2 hs.2.2 with rfl | h
    · refine .inr fun m' hm' => plan_exec.staged.pre_locord (by decide +kernel) ?_ ?_ hW
      · rcases hm' with rfl | rfl | rfl <;> decide +kernel
      · rcases hm' with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact .inl (by simpa [Adds] using h)

/-- **No ticket is handed out twice**, by `atomicAdd_tickets`, and under every subgroup model this is an execution. -/
theorem tickets (pol : SimtStepPolicy) : (∃ R, R.out = plan.runs.out ∧ VulkanDispatchExec pol dispatch R plan.exec) ∧
    ∀ m m', Adds m → Adds m' → (plan.exec.ev m).readVal = (plan.exec.ev m').readVal → m = m' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, -, -, h, -, he⟩ := vulkanDispatch_mono (lockstep_weakensTo pol) plan_exec
    exact ⟨R, h, he⟩
  have offset_ : ∀ {m c}, Adds m → (plan.exec.ev m).touches plan.exec.layout c = true →
      (plan.exec.ev m).offset plan.exec.layout c < 4 := by
    intro m c hm ht
    have h1 := touches_iff.1 ht
    have h2 : (plan.exec.ev m).width = 4 := by rcases hm with rfl | rfl | rfl <;> decide +kernel
    simp only [MemEvent.offset]; omega
  have source_ : ∀ m, Adds m → ∀ k, k < 4 → plan.exec.src m k = some (if m = 6 then 0 else m - 1) := by
    intro m hm k hk
    have : ∀ m ∈ [6, 7, 8], ∀ k ∈ List.range 4, plan.exec.src m k = some (if m = 6 then 0 else m - 1) := by decide +kernel
    exact this m (by simpa [Adds] using hm) k (List.mem_range.mpr hk)
  have init_ : ∀ m c, Adds m → plan.exec.initAt c m →
      (plan.exec.init c).toNat = byteOf 5 ((plan.exec.ev m).offset plan.exec.layout c) := by
    intro m c hm hi
    have hi := hi.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    have := (source_ m hm _ (offset_ hm hi.1.2)).symm.trans hi.2
    cases this
  have pre_ : ∀ m c w, Adds m → ¬ Adds w → plan.exec.rfAt c w m →
      (plan.exec.ev w).writtenByte plan.exec.layout c = byteOf 5 ((plan.exec.ev m).offset plan.exec.layout c) := by
    intro m c w hm hw hrf
    have hs := (source_spec plan_allowed.1.wf hrf).2.2.2
    have hr := hrf.2.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    have he := Option.some.inj ((source_ m hm _ (offset_ hm hr.1.2)).symm.trans hr.2)
    obtain rfl : m = 6 := by
      rcases hm with rfl | rfl | rfl
      · rfl
      · exact absurd (.inl he.symm) hw
      · exact absurd (.inr (.inl he.symm)) hw
    rw [hs, MemEvent.readByte, show (plan.exec.ev 6).readVal = 5 by decide +kernel]
  obtain ⟨l, hnd, hmem, h⟩ := atomicAdd_tickets plan_allowed.1 counter (v₀ := 5) init_ pre_
    fun m hm => by rcases hm with rfl | rfl | rfl <;> decide +kernel
  refine (h fun m hm => ?_).2
  have hl : l.length ≤ 3 := by
    have hp : l.Perm [6, 7, 8] := (List.perm_ext_iff_of_nodup hnd (by decide)).2 fun m => by rw [hmem]; simp [Adds]
    exact Nat.le_of_eq hp.length_eq
  have hw : (plan.exec.ev m).width = 4 := by rcases hm with rfl | rfl | rfl <;> decide +kernel
  rw [hw]
  exact Nat.le_trans (Nat.add_le_add_left hl _) (by decide)

#leanspv_verify_axioms counter
#leanspv_verify_axioms tickets

end LeanSpv.Vulkan.Counter
