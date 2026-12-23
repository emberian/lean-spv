import LeanSpv.Simt.Litmus

/-!
# Dynamic blocks in loops (`LeanSpv.Simt.LoopLitmus`)

Each loop iteration has its own dynamic blocks, and lanes that leave a loop in different iterations
meet again in one merge block. Both facts are observable through subgroup operations. Fig. 5 is
checked over all `SCF` executions (which include those of `CM` and `SM`), and the smaller `exitLoop`,
which shows both facts, over all `SSO` executions.
-/

namespace LeanSpv.Simt.Litmus

open LeanSpv.Core LeanSpv.Cfg

/-- Registers for the loops: those of `regs`, and `6` = 2, `7` = 3. -/
def loopStart (prog : Prog) : State 2 :=
  init prog (fun _ => true) (fun t => regs t ++ [(6, u32 2), (7, u32 3)]) []

/-- Fig. 5, recording the results as base-4 digits:
`for (i = 0; i < 3; i++) { if (tid == i || i == 2) acc = 4 * acc + subgroupAdd(1); }` -/
def fig5 : Prog := ⟨[
  { label := 10, term := .branch 11 },
  { label := 11, merge := .loopMerge 17 16, term := .branch 12,
    phis := [⟨20, [(2, 10), (31, 16)]⟩, ⟨21, [(2, 10), (30, 16)]⟩] },
  { label := 12, term := .branchCond 22 13 17, body := [.bin 22 .uLessThan 20 7] },
  { label := 13, merge := .selectionMerge 15, term := .branchCond 25 14 15,
    body := [.bin 23 .iEqual 1 20, .bin 24 .iEqual 20 6, .bin 25 .logicalOr 23 24] },
  { label := 14, term := .branch 15,
    body := [.group 26 (.arith .iAdd .reduce) [3], .bin 27 .shiftLeftLogical 21 6,
      .bin 28 .iAdd 27 26] },
  { label := 15, term := .branch 16, phis := [⟨30, [(28, 14), (21, 13)]⟩] },
  { label := 16, term := .branch 11, body := [.bin 31 .iAdd 20 3] },
  { label := 17, term := .return_ }]⟩

theorem fig5_valid : StructurallyValid fig5 := checkStructuredCfgFast_sound _ (by decide +kernel)

/-- Lane 0 is alone in iteration 0, lane 1 in iteration 1, and both take part in iteration 2: each
lane records a 1 and then a 2. -/
theorem fig5_all {tr : List Emit} {s : State 2} (h : Exec SCF env fig5 (loopStart fig5) tr s) :
    (s.core.ub.isNone && (!isDone s ||
      (reg s 0 21 == some (u32 0b0110) && reg s 1 21 == some (u32 0b0110)))) = true :=
  explored_all (fuel := 500) (P := fun s => s.core.ub.isNone && (!isDone s ||
    (reg s 0 21 == some (u32 0b0110) && reg s 1 21 == some (u32 0b0110)))) rfl
    (by decide +kernel) h

/-- `for (i = 0; ; i++) { if (tid == i) { a = subgroupAdd(1); break; } }  b = subgroupAdd(1);` -/
def exitLoop : Prog := ⟨[
  { label := 10, term := .branch 11 },
  { label := 11, merge := .loopMerge 17 16, term := .branch 12,
    phis := [⟨20, [(2, 10), (31, 16)]⟩] },
  { label := 12, term := .branchCond 22 13 16, body := [.bin 22 .iEqual 20 1] },
  { label := 13, term := .branch 17, body := [.group 39 (.arith .iAdd .reduce) [3]] },
  { label := 16, term := .branch 11, body := [.bin 31 .iAdd 20 3] },
  { label := 17, term := .return_, body := [.group 40 (.arith .iAdd .reduce) [3]] }]⟩

theorem exitLoop_valid : StructurallyValid exitLoop :=
  checkStructuredCfgFast_sound _ (by decide +kernel)

/-- Both lanes execute the `subgroupAdd` in the loop, in different iterations, hence in different
dynamic blocks: `a = 1`. The one after the loop waits for both lanes, although they left in different
iterations: `b = 2`. -/
theorem exitLoop_all {tr : List Emit} {s : State 2}
    (h : Exec SSO env exitLoop (loopStart exitLoop) tr s) :
    (s.core.ub.isNone && (!isDone s || (List.finRange 2).all fun t =>
      reg s t 39 == some (u32 1) && reg s t 40 == some (u32 2))) = true :=
  explored_all (fuel := 2000) (P := fun s => s.core.ub.isNone && (!isDone s ||
    (List.finRange 2).all fun t => reg s t 39 == some (u32 1) && reg s t 40 == some (u32 2))) rfl
    (by decide +kernel) h

/-- A schedule that always takes the first enabled choice. -/
def firstEnabled (pol : SimtStepPolicy) (prog : Prog) : Nat → State 2 → List (Choice 2)
  | 0, _ => []
  | k + 1, s => match (choices pol prog s).find? fun c => (step pol env prog s c).isSome with
    | none => []
    | some c => match step pol env prog s c with
      | none => []
      | some r => c :: firstEnabled pol prog k r.1

/-- Fig. 5 does run to completion. -/
theorem fig5_completes : ∃ tr s, Exec SCF env fig5 (loopStart fig5) tr s ∧ isDone s = true :=
  exec_of_schedule (P := isDone) (firstEnabled SCF fig5 100 (loopStart fig5)) (by decide +kernel)

#leanspv_verify_axioms fig5_all
#leanspv_verify_axioms exitLoop_all
#leanspv_verify_axioms fig5_completes

end LeanSpv.Simt.Litmus
