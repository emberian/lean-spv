import LeanSpv.Verify.Lanes
import LeanSpv.Verify.WrongBinaries
import LeanSpv.Vulkan.Witness
import LeanSpv.Memory.Litmus.Notation
import LeanSpv.Simt.Hierarchy

/-!
# Compiled kernels that are wrong (`LeanSpv.Verify.KernelTeeth`)

* `MissingBarrier.races`: the reduction of `SubgroupReduce` compiled without its `barrier()` has a consistent
  execution with a data race, in which the host reads a partial sum.
* `DivergentBarrier.undefined`: a barrier that only one lane of a subgroup executes is undefined behaviour.
* `InactiveShuffle.undefined`: so is storing what a shuffle reads from a lane that does not take part.

Each is stated about the words of a `.spv` file that passes validation, and the undefined behaviour is reached under all
four subgroup models.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-! ## A scheduler -/

section
variable {n : Nat} {pol : SimtStepPolicy} {env : Env} {prog : Prog}

/-- The first step that some lane can take, all lanes of its dynamic block together if the policy asks for that.
Loads return 0. -/
def firstStep (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) : Option (State n × List Emit) :=
  (List.finRange n).findSome? fun t =>
    let th := s.core.threads t
    [Choice.collective t ((lanes (s.core.atSite th.dyn th.pc)).map (·, 0)), .group t, .lane t 0].findSome?
      (step pol env prog s)

/-- At most `k` steps of this scheduler. -/
def drive (pol : SimtStepPolicy) (env : Env) (prog : Prog) : Nat → State n → State n
  | 0, s => s
  | k + 1, s => match firstStep pol env prog s with
    | none => s
    | some r => drive pol env prog k (State.tabulate r.1)

theorem drive_exec : ∀ (k : Nat) (s : State n), ∃ tr, Simt.Exec pol env prog s tr (drive pol env prog k s)
  | 0, s => ⟨[], .nil⟩
  | k + 1, s => by
    unfold drive
    split
    · exact ⟨[], .nil⟩
    · rename_i r hr
      obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some hr
      obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some ht
      obtain ⟨tr, h⟩ := drive_exec k (State.tabulate r.1)
      rw [State.tabulate_eq] at h ⊢
      exact ⟨_, (Simt.Exec.one c hc).trans h⟩

/-- If the most synchronous model reaches undefined behaviour, all four do. -/
theorem unsafe_of_drive {s : State n} {k : Nat} (h : (drive CM env prog k s).core.ub.isSome = true) :
    ∀ p ∈ [CM, SM, SCF, SSO], ¬ Safe p env prog s := by
  intro p hp hsafe
  obtain ⟨tr, he⟩ := drive_exec (pol := CM) (env := env) (prog := prog) k s
  have hw : CM.weakensTo p = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨s', he', hc⟩ := exec_mono hw he
  have := hsafe tr s' he'
  rw [hc] at this
  rw [this] at h; cases h

end

/-! ## No barrier -/

namespace MissingBarrier

/-- Two subgroups of four lanes, with the inputs 1, …, 8. -/
def dispatch : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 2
  sgSize := 4
  regs w g t := entry.regs 4 w g t
  mem := [
    .ofWords .storageBuffer 0 .u32 ((List.range 8).map fun i => some (BitVec.ofNat 64 (i + 1))),
    .ofWords .workgroup 33 .u32 (List.replicate 2 none),
    .ofWords .storageBuffer 1 .u32 [some 0]]

/-- Lane `t` of subgroup `g` makes steps `a`, …, `a + n - 1`. Step 11 loads its input, and steps 26 and 28 of invocation 0
load the partial sums: its own, 10, and that of subgroup 1, which it does not see. -/
def lane (g : Nat) (t : Fin 4) (a n : Nat) : List (Choice 4) := (List.range' a n).map fun j =>
  .lane t (if j = 11 then 4 * g + t.val + 1 else if g = 0 ∧ j = 26 then 10 else 0)

/-- The events: 0–8 host writes, 9 and 10 host operations; 11–14 inputs of subgroup 0, 15 store of its sum, 16 and 17
loads of both sums, 18 store of the total; 19–22 inputs of subgroup 1, 23 store of its sum; 24 and 25 host operations;
26–34 host reads. -/
def plan : Plan dispatch where
  choices _ g := (List.finRange 4).flatMap (fun t => lane g t 0 12) ++ [.group 0] ++
    lane g 0 13 (if g = 0 then 22 else 13) ++ [1, 2, 3].flatMap fun t => lane g t 13 8
  out l := if l.binding = 0 then .ofNat (l.byteAddr / 4 + 1) else 10
  rf := List.replicate 11 [] ++ (List.range 4).map from4 ++ [[], from4 15, init4, []] ++
    [4, 5, 6, 7].map from4 ++ [[], [], []] ++ (List.range 8).map from4 ++ [from4 18]
  co := List.range 9 ++ [15, 23, 18]

theorem plan_racy : Litmus.Racy (plan.exec SSO) := .check (by decide +kernel)

/-- **`#tooth`: without the barrier there is a consistent execution with a data race**, and in it the host does not read
1 + 2 + … + 8. -/
theorem races : CompilesTo words entry ∧ dispatch.prog = entry.prog ∧
    VulkanDispatchExec SSO dispatch (plan.runs SSO) (plan.exec SSO) ∧ HasDataRace (plan.exec SSO) ∧
    (plan.runs SSO).out ⟨.storageBuffer, 1, 0⟩ = 10 :=
  ⟨binary, rfl, Plan.sound (by decide +kernel) (by decide +kernel) plan_racy.1, plan_racy.2, by decide⟩

#leanspv_verify_axioms races

end MissingBarrier

/-! ## A barrier in divergent control flow -/

namespace DivergentBarrier

/-- Two subgroups of two lanes. -/
def dispatch : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 2
  sgSize := 2
  regs w g t := entry.regs 2 w g t
  mem := [.ofWords .storageBuffer 0 .u32 (List.replicate 4 (some 0))]

/-- **`#tooth`: a barrier that one lane skips is undefined**, under every subgroup model. -/
theorem undefined : CompilesTo words entry ∧ dispatch.prog = entry.prog ∧ ∀ g : Fin 2,
    (drive CM (dispatch.env 0 g) prog 60 (dispatch.start 0 g)).core.ub = some .divergentBarrier ∧
    ∀ p ∈ [CM, SM, SCF, SSO], ¬ Safe p (dispatch.env 0 g) prog (dispatch.start 0 g) := by
  have h : ∀ g : Fin 2, (drive CM (dispatch.env 0 g) prog 60 (dispatch.start 0 g)).core.ub = some .divergentBarrier := by
    decide +kernel
  exact ⟨binary, rfl, fun g => ⟨h g, unsafe_of_drive (k := 60) (by rw [h g]; rfl)⟩⟩

#leanspv_verify_axioms undefined

end DivergentBarrier

/-! ## A shuffle from an inactive lane -/

namespace InactiveShuffle

/-- One subgroup of two lanes. -/
def dispatch : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 1
  sgSize := 2
  regs w g t := entry.regs 2 w g t
  mem := [.ofWords .storageBuffer 0 .u32 (List.replicate 2 (some 0))]

/-- **`#tooth`: using what a shuffle reads from an inactive lane is undefined**, under every subgroup model. -/
theorem undefined : CompilesTo words entry ∧ dispatch.prog = entry.prog ∧
    (drive CM (dispatch.env 0 0) prog 60 (dispatch.start 0 0)).core.ub = some .taintedPoison ∧
    ∀ p ∈ [CM, SM, SCF, SSO], ¬ Safe p (dispatch.env 0 0) prog (dispatch.start 0 0) := by
  have h : (drive CM (dispatch.env 0 0) prog 60 (dispatch.start 0 0)).core.ub = some .taintedPoison := by decide +kernel
  exact ⟨binary, rfl, h, unsafe_of_drive (k := 60) (by rw [h]; rfl)⟩

#leanspv_verify_axioms undefined

end InactiveShuffle

end LeanSpv.Verify
