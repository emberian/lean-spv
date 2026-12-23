import LeanSpv.Verify.FissionNoBarrierBinary
import LeanSpv.Verify.FissionBufferBarrierBinary
import LeanSpv.Vulkan.Witness
import LeanSpv.Memory.Litmus.Notation

/-!
# The scan of `FissionScan` with a wrong barrier (`LeanSpv.Verify.FissionScanTeeth`)

The same source for two subgroups of one lane, compiled without `barrier()` (`FissionNoBarrier`), and with a control
barrier whose semantics name buffer memory instead of `WorkgroupMemory` (`FissionBufferBarrier`). Both pass the
complete validator and `spirv-val`. Each has a consistent execution with a data race on the totals, in which the second
subgroup does not see what the first has collected, so that its transactions start from a wrong accumulator.
-/

namespace LeanSpv.Verify.FissionScanTeeth

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-- Two subgroups of one lane, so that the executions are small; start value 0, cap 1000, fees 1 and 2. -/
def dispatch (e : Entry) : Dispatch where
  prog := e.prog
  numWg := 1
  sgPerWg := 2
  sgSize := 1
  regs w g t := e.regs 1 w g t
  mem := [
    .ofWords .storageBuffer 0 .u32 (some 0 :: some 1000 :: (List.range 2).map fun i => some (BitVec.ofNat 64 (i + 1))),
    .ofWords .workgroup 42 .u32 (List.replicate 2 none),
    .ofWords .storageBuffer 1 .u32 (List.replicate 2 (some 0))]

/-- The step of the second subgroup operation: each lane, being the last of its subgroup, has left a total, and that of
subgroup 1 picks one up. `k` is 1 if there is a barrier. -/
def join : Nat := 22
def carry (k g : Nat) : Nat := join + k + if g = 1 then 8 else 6

/-- Steps `a`, …, `b - 1` of a lane: step 13 loads its fee, the cap comes 6 steps after the second operation, and all
other loads give 0. Among them is the total of subgroup 0, for which 0 is the stale value. -/
def run (k g : Nat) (t : Fin 1) (a b : Nat) : List (Choice 1) := (List.range' a (b - a)).map fun j =>
  .lane t (if j = 13 then g + 1 else if j = carry k g + 6 then 1000 else 0)

def lanes (f : Fin 1 → List (Choice 1)) : List (Choice 1) := (List.finRange 1).flatMap f

/-- What the host reads: the inputs, and results of which the second lacks the 1 of subgroup 0. -/
def out (l : MemLoc) : UInt64 :=
  (if l.binding = 0 then [0, 1000, 1, 2] else [0, 0]).getD (l.byteAddr / 4) 0

/-! ## No barrier -/

/-- The events: 0–7 the host; 8 the fee of subgroup 0, 9 its total, 10–12 its result with two loads; 13 the fee of subgroup
1, 14 its total, 15 the stale load, 16–18 its result; 19–26 the host. -/
def planNone : Plan (dispatch FissionNoBarrier.entry) where
  choices _ g := lanes (run 0 g · 0 14) ++ [.group 0] ++ lanes (fun t => run 0 g t 15 (carry 0 g)) ++ [.group 0] ++
    lanes fun t => run 0 g t (carry 0 g + 1) (carry 0 g + 11)
  out := out
  rf := List.replicate 8 [] ++ [from4 2, [], from4 0, from4 1, [], from4 3, [], init4, from4 0, from4 1, [], [], []] ++
    (List.range 4).map from4 ++ [from4 12, from4 18]
  co := List.range 6 ++ [9, 14, 12, 18]

theorem planNone_racy : Litmus.Racy (planNone.exec SSO) := .check (by decide +kernel)

/-- **`#tooth`: without the barrier there is a consistent execution with a data race**, in which transaction 1 starts from
0 and not from 1. -/
theorem noBarrier_races : CompilesTo FissionNoBarrier.words FissionNoBarrier.entry ∧
    (dispatch FissionNoBarrier.entry).prog = FissionNoBarrier.entry.prog ∧
    VulkanDispatchExec SSO (dispatch FissionNoBarrier.entry) (planNone.runs SSO) (planNone.exec SSO) ∧ HasDataRace (planNone.exec SSO) ∧
    (planNone.runs SSO).out ⟨.storageBuffer, 1, 4⟩ = 0 :=
  ⟨FissionNoBarrier.binary, rfl, Plan.sound (by decide +kernel) (by decide +kernel) planNone_racy.1, planNone_racy.2, by decide⟩

/-! ## A barrier without `WorkgroupMemory` -/

/-- As above, with the barrier of each subgroup at 10 and 16. The stale load is event 17. -/
def planBuffer : Plan (dispatch FissionBufferBarrier.entry) where
  choices _ g := lanes (run 1 g · 0 14) ++ [.group 0] ++ lanes (fun t => run 1 g t 15 (join + 1)) ++ [.group 0] ++
    lanes (fun t => run 1 g t (join + 2) (carry 1 g)) ++ [.group 0] ++
    lanes fun t => run 1 g t (carry 1 g + 1) (carry 1 g + 11)
  out := out
  rf := List.replicate 8 [] ++ [from4 2, [], [], from4 0, from4 1, [], from4 3, [], [], init4, from4 0, from4 1, [], [], []] ++
    (List.range 4).map from4 ++ [from4 13, from4 20]
  co := List.range 6 ++ [9, 15, 13, 20]

theorem planBuffer_racy : Litmus.Racy (planBuffer.exec SSO) := .check (by decide +kernel)

/-- **`#tooth`: a barrier without `WorkgroupMemory` semantics does not help**: the same race is there. -/
theorem bufferBarrier_races : CompilesTo FissionBufferBarrier.words FissionBufferBarrier.entry ∧
    (dispatch FissionBufferBarrier.entry).prog = FissionBufferBarrier.entry.prog ∧
    VulkanDispatchExec SSO (dispatch FissionBufferBarrier.entry) (planBuffer.runs SSO) (planBuffer.exec SSO) ∧
    HasDataRace (planBuffer.exec SSO) ∧ (planBuffer.runs SSO).out ⟨.storageBuffer, 1, 4⟩ = 0 :=
  ⟨FissionBufferBarrier.binary, rfl, Plan.sound (by decide +kernel) (by decide +kernel) planBuffer_racy.1,
    planBuffer_racy.2, by decide⟩

#leanspv_verify_axioms noBarrier_races
#leanspv_verify_axioms bufferBarrier_races

end LeanSpv.Verify.FissionScanTeeth
