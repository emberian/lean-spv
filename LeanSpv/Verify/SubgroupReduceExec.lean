import LeanSpv.Verify.SubgroupReduce
import LeanSpv.Vulkan.Timed
import LeanSpv.Vulkan.Witness

/-!
# An execution of the Wave32 reduction (`LeanSpv.Verify.SubgroupReduceExec`)

`SubgroupReduce.correct` speaks about all consistent executions. This file exhibits one, with its 267 events, for the
inputs 1, …, 64, so the hypothesis of that theorem can be met.
-/

namespace LeanSpv.Verify.SubgroupReduce.Example

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-- Inputs 1, …, 64. -/
def x (i : Fin 64) : UInt32 := .ofNat (i.val + 1)

/-- Steps `a`, …, `b - 1` of lane `t` of subgroup `g`. Step 11 loads the input, and steps 27 and 29 of invocation 0 the
partial sums. -/
def run (g : Nat) (t : Fin 32) (a b : Nat) : List (Choice 32) := (List.range' a (b - a)).map fun j =>
  .lane t (if j = 11 then 32 * g + t.val + 1 else if j = 27 then 528 else if j = 29 then 1552 else 0)

/-- To the reduction, to the barrier, and to the end. -/
def choices (g : Nat) : List (Choice 32) :=
  let all (f : Fin 32 → List (Choice 32)) := (List.finRange 32).flatMap f
  let bar (t : Fin 32) := if t.val = 0 then 22 else 17
  all (run g · 0 12) ++ [.group 0] ++ all (fun t => run g t 13 (bar t)) ++ [.group 0] ++
    all fun t => run g t (bar t + 1) (bar t + if g = 0 ∧ t.val = 0 then 14 else 5)

/-- The events: 0–64 host writes, 65 and 66 host operations; 67–98 inputs of subgroup 0, 99 store of its sum, 100–131
barrier, 132 and 133 loads of the sums, 134 store of the total; 135–166 inputs of subgroup 1, 167 store of its sum,
168–199 barrier; 200 and 201 host operations; 202–266 host reads. -/
def plan : Plan (dispatch x) where
  choices _ g := choices g
  out l := if l.binding = 0 then .ofNat (l.byteAddr / 4 + 1) else 2080
  rf := List.replicate 67 [] ++ (List.range 32).map from4 ++ List.replicate 33 [] ++ [from4 99, from4 167, []] ++
    (List.range' 32 32).map from4 ++ List.replicate 35 [] ++ (List.range 64).map from4 ++ [from4 134]
  co := List.range 65 ++ [99, 167, 134]

/-- The host's operations before the dispatch, the invocations with all barriers at once, and the host's operations
after it. -/
def time (e : MemEvent) : Nat :=
  if e.thread.queueFamily = 0 then 67 + (if e.isCBAR then 2 else e.poIndex)
  else if e.poIndex < 67 then e.poIndex else 10 + e.poIndex

set_option maxHeartbeats 2000000 in
theorem plan_consistent : VulkanConsistent plan.exec := timedOk_consistent (t := time) (by decide +kernel)

theorem plan_runs : plan.runsOk = true := by decide +kernel
theorem plan_noPrivate : Plan.noPrivate (dispatch x) = true := by decide +kernel
theorem plan_total : plan.out sumAt = 2080 := by decide +kernel

/-- **The dispatch has an execution**, … -/
theorem exec : VulkanDispatchExec SSO (dispatch x) plan.runs plan.exec :=
  plan.sound plan_runs plan_noPrivate plan_consistent

/-- … and it computes 1 + 2 + … + 64. -/
theorem exec_total : plan.runs.out sumAt = 2080 := plan_total

#leanspv_verify_axioms exec
#leanspv_verify_axioms exec_total

end LeanSpv.Verify.SubgroupReduce.Example
