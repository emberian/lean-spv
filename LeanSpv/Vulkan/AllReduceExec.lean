import LeanSpv.Vulkan.AllReduce
import LeanSpv.Vulkan.Timed
import LeanSpv.Vulkan.Witness

/-!
# An execution of the cross-subgroup sum (`LeanSpv.Vulkan.AllReduceExec`)

`allReduce_correct` speaks about all consistent executions. This file exhibits one, with its 124 events, for
the inputs 1, …, 8: so the hypotheses of that theorem, and those of
`epoch_disjoint_dispatch_raceFree_and_deterministic`, hold together of a compiled shader.
-/

namespace LeanSpv.Vulkan.AllReduce.Example

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory

/-- Inputs 1, …, 8. -/
def x (i : Fin 8) : UInt32 := .ofNat (i.val + 1)

/-- The partial sum invocation `i` holds after round `r`. -/
def partial_ : Nat → Nat → Nat
  | 0, i => i + 1
  | r + 1, i => partial_ r i + partial_ r (i ^^^ 2 ^ r)

/-- What the shared load of round `r` returns to invocation `i`. -/
def loaded (i : Nat) : Nat → Nat
  | 0 => i + 1
  | r + 1 => partial_ r (i ^^^ 2 ^ r)

/-- Step `j` of invocation `i`. The loads are steps 11, 21, 35 and 51. -/
def oracle (i j : Nat) : Oracle := match [11, 21, 35, 51].idxOf? j with
  | some r => loaded i r
  | none => 0

/-- The lanes in lockstep; the barriers are steps 17, 30 and 44. -/
def choices (g : Nat) : List (Choice 4) :=
  let run (a b : Nat) := (List.range' a (b - a)).map fun j =>
    Choice.collective 0 ((List.finRange 4).map fun t => (t, oracle (g * 4 + t.val) j))
  run 0 17 ++ [.group 0] ++ run 18 30 ++ [.group 0] ++ run 31 44 ++ [.group 0] ++ run 45 56

/-- Index of the load of round `r` of invocation `i`. The stores of the subgroup are next. -/
def at_ (i r : Nat) : Nat := 18 + 44 * (i / 4) + 12 * r + i % 4

def plan : Plan (dispatch x) where
  choices _ g := choices g
  out l := if l.binding = 0 then .ofNat (l.byteAddr / 4 + 1) else 36
  rf :=
    let sg (g : Nat) := (List.range 4).flatMap fun r =>
      ((List.range 4).map fun t => let i := g * 4 + t
        from4 (if r = 0 then i else at_ (i ^^^ 2 ^ (r - 1)) (r - 1) + 4)) ++
      List.replicate (if r < 3 then 8 else 4) []
    List.replicate 18 [] ++ sg 0 ++ sg 1 ++ [[], []] ++ (List.range 8).map from4 ++
      (List.range 8).map fun i => from4 (at_ i 3 + 4)
  co := List.range 16 ++ (List.range 4).flatMap fun r => (List.range 8).map fun i => at_ i r + 4

/-- The host's operations before the dispatch, the 11 events of every invocation in lockstep, and the host's
operations after it. -/
def time (e : MemEvent) : Nat :=
  if e.thread.queueFamily = 0 then 18 + e.poIndex else if e.poIndex < 18 then e.poIndex else 11 + e.poIndex

theorem plan_consistent : VulkanConsistent plan.exec := timedOk_consistent (t := time) (by decide +kernel)

/-- The dispatch has an execution in lockstep, … -/
theorem plan_exec : VulkanDispatchExec Lockstep (dispatch x) plan.runs plan.exec :=
  Plan.sound (by decide +kernel) (by decide +kernel) plan_consistent

/-- … and so under every subgroup model. -/
theorem allReduce_exec (pol : SimtStepPolicy) : ∃ R, R.out = plan.runs.out ∧ VulkanDispatchExec pol (dispatch x) R plan.exec :=
  let ⟨R, _, _, h, _, he⟩ := vulkanDispatch_mono (lockstep_weakensTo pol) plan_exec
  ⟨R, h, he⟩

/-- The hypotheses of the epoch theorem hold of it, and it computes 1 + 2 + … + 8. -/
theorem allReduce_exec_result : EpochDisjoint (dispatch x) plan.runs plan.exec ∧ VulkanRaceFree plan.exec ∧
    ∀ i : Fin 8, plan.runs.out (outAt i) = 36 := by
  obtain ⟨v, hv⟩ := traces plan_exec
  refine ⟨Ev.disjoint plan_exec.staged hv, (allReduce_correct plan_exec).1, fun i => ?_⟩
  rw [(allReduce_correct plan_exec).2.2 i]
  decide

#leanspv_verify_axioms allReduce_exec
#leanspv_verify_axioms allReduce_exec_result

end LeanSpv.Vulkan.AllReduce.Example
