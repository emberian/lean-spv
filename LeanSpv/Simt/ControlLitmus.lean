import LeanSpv.Simt.Litmus
import LeanSpv.Cfg.OfModule

/-!
# Barriers, switches and calls (`LeanSpv.Simt.ControlLitmus`)
-/

namespace LeanSpv.Simt.Litmus

open LeanSpv.Core LeanSpv.Cfg

/-! ## Control barriers in divergent control flow -/

/-- A run cannot complete: it either has undefined behaviour `r` or can continue. -/
def Doomed {n : Nat} (r : UbReason) (prog : Prog) (s : State n) : Bool :=
  s.core.ub == some r ||
    (s.core.ub.isNone && !isDone s && !(succStates SSO env prog s).isEmpty)

/-- `if (tid == 0) barrier();` -/
def divergentBarrier (exec : Scope) : Prog := ⟨[
  { label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 13 },
  { label := 11, term := .branch 13, body := [.controlBarrier exec .workgroup .none] },
  { label := 13, term := .return_ }]⟩

/-- `if (tid == 0) return;  barrier();` -/
def returnBeforeBarrier (exec : Scope) : Prog := ⟨[
  { label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 13 },
  { label := 11, term := .return_ },
  { label := 13, term := .return_, body := [.controlBarrier exec .workgroup .none] }]⟩

theorem divergentBarrier_valid (e : Scope) : StructurallyValid (divergentBarrier e) ∧
    StructurallyValid (returnBeforeBarrier e) :=
  ⟨checkStructuredCfgFast_sound _ (by cases e <;> decide +kernel),
    checkStructuredCfgFast_sound _ (by cases e <;> decide +kernel)⟩

/-- Whatever the schedule, a run is never complete and never stuck without `divergentBarrier`, and
under every policy some run reaches it. -/
theorem divergent_controlBarrier_ub :
    (∀ tr s, Exec SSO env (divergentBarrier .workgroup) (start (n := 2) (divergentBarrier .workgroup) [])
      tr s → Doomed .divergentBarrier (divergentBarrier .workgroup) s = true) ∧
    (∀ tr s, Exec SSO env (returnBeforeBarrier .subgroup)
      (start (n := 2) (returnBeforeBarrier .subgroup) []) tr s →
      Doomed .divergentBarrier (returnBeforeBarrier .subgroup) s = true) ∧
    ∀ p ∈ [CM, SM, SCF, SSO],
      ¬ Safe p env (divergentBarrier .workgroup) (start (n := 2) (divergentBarrier .workgroup) []) := by
  refine ⟨fun _ _ h => explored_all (fuel := 200)
      (P := Doomed .divergentBarrier (divergentBarrier .workgroup)) rfl (by decide +kernel) h,
    fun _ _ h => explored_all (fuel := 200)
      (P := Doomed .divergentBarrier (returnBeforeBarrier .subgroup)) rfl (by decide +kernel) h, ?_⟩
  intro p hp hsafe
  obtain ⟨tr, s, he, hs⟩ := exec_of_schedule (n := 2) (pol := CM) (env := env)
    (prog := divergentBarrier .workgroup) (s := start (divergentBarrier .workgroup) [])
    (P := fun s => s.core.ub == some .divergentBarrier)
    [.collective 0 [(0, 0), (1, 0)], .collective 0 [(0, 0), (1, 0)], .collective 0 [(0, 0)], .group 0]
    (by decide +kernel)
  have hw : CM.weakensTo p = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨s', he', hc⟩ := exec_mono hw he
  have := hsafe tr s' he'
  rw [hc, beq_iff_eq.mp hs] at this
  cases this

/-- With `fullSubgroupBarrier := false` a `Subgroup` barrier synchronizes the lanes that reach it; a
`Workgroup` barrier needs all lanes regardless. -/
theorem tangled_subgroupBarrier {tr : List Emit} {s : State 2}
    (h : Exec SSO { fullSubgroupBarrier := false } (divergentBarrier .subgroup)
      (start (divergentBarrier .subgroup) []) tr s) : s.core.ub = none := by
  have := explored_all (fuel := 200) (P := fun s => s.core.ub.isNone) rfl (by decide +kernel) h
  simpa using this

/-- Lanes that were never launched are not waited for. -/
theorem partial_subgroup_barrier {tr : List Emit} {s : State 2}
    (h : Exec SSO env (divergentBarrier .workgroup)
      (init (divergentBarrier .workgroup) (fun t => t.val == 0) regs []) tr s) : s.core.ub = none := by
  have := explored_all (fuel := 200) (P := fun s => s.core.ub.isNone) rfl (by decide +kernel) h
  simpa using this

/-- `for (i = 0; i < 2; i++) barrier();` in all lanes. Register `6` is 2. -/
def barrierLoop : Prog := ⟨[
  { label := 10, term := .branch 11 },
  { label := 11, merge := .loopMerge 17 16, term := .branchCond 22 16 17, phis := [⟨20, [(2, 10), (31, 16)]⟩],
    body := [.bin 22 .uLessThan 20 6] },
  { label := 16, term := .branch 11,
    body := [.controlBarrier .workgroup .workgroup .none, .bin 31 .iAdd 20 3] },
  { label := 17, term := .return_ }]⟩

theorem barrierLoop_valid : StructurallyValid barrierLoop :=
  checkStructuredCfgFast_sound _ (by decide +kernel)

def barrierLoopStart : State 2 :=
  init barrierLoop (fun _ => true) (fun t => regs t ++ [(6, u32 2)]) []

def twoBarriers (s : State 2) : Bool := s.core.ub.isNone && (!isDone s || s.core.barriers == 2)

theorem barrierLoop_all {tr : List Emit} {s : State 2} (h : Exec SSO env barrierLoop barrierLoopStart tr s) :
    twoBarriers s = true :=
  explored_all (fuel := 1000) (P := twoBarriers) rfl (by decide +kernel) h

/-- A barrier that all lanes execute in every iteration is defined, and executes twice. -/
theorem uniform_controlBarrier_ok :
    Safe SSO env barrierLoop barrierLoopStart ∧
    ∀ tr s, Exec SSO env barrierLoop barrierLoopStart tr s → s.core.done → s.core.barriers = 2 := by
  constructor
  · intro tr s he
    have := barrierLoop_all he
    simp only [twoBarriers, Bool.and_eq_true] at this
    simpa using this.1
  · intro tr s he hd
    have := barrierLoop_all he
    simpa [twoBarriers, (isDone_iff s).mpr hd] using (Bool.and_eq_true_iff.mp this).2

/-! ## 64-bit selectors -/

/-- Case literals of a decoded `OpSwitch` keep both words. -/
theorem case_literals :
    literalValue [5] = some 5 ∧ literalValue [5, 1] = some 0x100000005 ∧
    literalValue [5, 0] = some 5 ∧ literalValue [0xFFFFFFFF, 0xFFFFFFFF] = some 0xFFFFFFFFFFFFFFFF := by
  decide +kernel

/-- A decoded `OpSwitch` whose two case literals agree in their low-order words. -/
theorem decoded_switch :
    termOfInst { raw := default, op := .OpSwitch, operands := #[⟨.IdRef, [7]⟩, ⟨.IdRef, [13]⟩,
        ⟨.LiteralContextDependentNumber, [5, 1]⟩, ⟨.IdRef, [11]⟩,
        ⟨.LiteralContextDependentNumber, [5, 0]⟩, ⟨.IdRef, [12]⟩] } =
      .switch 7 13 [(0x100000005, 11), (5, 12)] := by
  decide +kernel

/-- `switch (x) { case 0x1'00000005: … case 5: … default: … }` -/
def switch64 : Block Instr :=
  { label := 10, merge := .selectionMerge 14,
    term := .switch 1 13 [(0x0000000100000005, 11), (0x0000000000000005, 12)] }

/-- Label of the block a lane goes to when the selector is `v`. -/
def switchTarget (v : Scalar) : Res Id := do
  let th ← execTerm { dyn := .entry 10, regs := [(1, .scalar v)] } switch64
  .ok th.dyn.label

/-- Selectors that agree in their low 32 bits take different cases. -/
theorem switch_64bit :
    switchTarget (.u64 0x0000000100000005) = .ok 11 ∧ switchTarget (.u64 5) = .ok 12 ∧
    switchTarget (.u64 0x0000000200000005) = .ok 13 ∧ switchTarget (.u32 5) = .ok 12 ∧
    switchTarget .poison = .ub .taintedPoison ∧ switchTarget (.bool true) = .ub .illTyped := by
  decide +kernel

/-! ## Case constructs that fall through -/

/-- `switch (tid) { case 0: /* fall through */ case 1: c = subgroupAdd(1); break; default: }` -/
def fallThrough : Prog := ⟨[
  { label := 10, merge := .selectionMerge 14, term := .switch 1 13 [(0, 11), (1, 12)] },
  { label := 11, term := .branch 12 },
  { label := 12, term := .branch 14, body := [.group 24 (.arith .iAdd .reduce) [3]] },
  { label := 13, term := .branch 14 },
  { label := 14, term := .return_ }]⟩

/-- `switch (tid) { case 0: /* fall through */ default: c = subgroupAdd(1); }` -/
def fallToDefault : Prog := ⟨[
  { label := 10, merge := .selectionMerge 14, term := .switch 1 12 [(0, 11)] },
  { label := 11, term := .branch 12 },
  { label := 12, term := .branch 14, body := [.group 24 (.arith .iAdd .reduce) [3]] },
  { label := 14, term := .return_ }]⟩

theorem fallThrough_valid : StructurallyValid fallThrough ∧ StructurallyValid fallToDefault :=
  ⟨checkStructuredCfgFast_sound _ (by decide +kernel), checkStructuredCfgFast_sound _ (by decide +kernel)⟩

/-- Both lanes count two. -/
def bothCounted (s : State 2) : Bool :=
  s.core.ub.isNone && (!isDone s || (reg s 0 24 == some (u32 2) && reg s 1 24 == some (u32 2)))

/-- **A lane that falls through into a case construct meets the lanes that branched there from the switch.** Lane 0
comes from `case 0`, lane 1 from the header, and the collective counts both in every execution of every model. -/
theorem fallThrough_reconverges {tr : List Emit} {s : State 2} :
    (Exec SSO env fallThrough (start fallThrough []) tr s → bothCounted s = true) ∧
    (Exec SSO env fallToDefault (start fallToDefault []) tr s → bothCounted s = true) :=
  ⟨explored_all (fuel := 1000) (P := bothCounted) rfl (by decide +kernel),
    explored_all (fuel := 1000) (P := bothCounted) rfl (by decide +kernel)⟩

/-! ## Calls -/

/-- `uint count() { uint a = subgroupAdd(1); if (tid == 0) return a; return a + subgroupAdd(1); }` -/
def count : FnDef where
  body := ⟨[
    { label := 50, merge := .selectionMerge 52, term := .branchCond 5 51 52,
      body := [.group 61 (.arith .iAdd .reduce) [3]] },
    { label := 51, term := .returnVal 61 },
    { label := 52, term := .returnVal 63, body := [.group 62 (.arith .iAdd .reduce) [3],
      .bin 63 .iAdd 61 62] }]⟩

/-- `a = count(); c = subgroupAdd(1);` -/
def earlyReturn : Prog := link
  ⟨[{ label := 10, term := .return_,
      body := [.call (some 20) count.callee [], .group 24 (.arith .iAdd .reduce) [3]] }]⟩ [count]

/-- `uint sum(uint x) { return subgroupAdd(x); }` -/
def sum : FnDef where
  params := [70]
  body := ⟨[{ label := 50, term := .returnVal 61, body := [.group 61 (.arith .iAdd .reduce) [70]] }]⟩

/-- `if (tid == 0) b = sum(1); else b = sum(1); c = sum(b);` -/
def callSitesMain : Prog := ⟨[
  { label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 12 },
  { label := 11, term := .branch 13, body := [.call (some 21) sum.callee [3]] },
  { label := 12, term := .branch 13, body := [.call (some 22) sum.callee [3]] },
  { label := 13, term := .return_, body := [.call (some 24) sum.callee [23]],
    phis := [⟨23, [(21, 11), (22, 12)]⟩] }]⟩

def callSites : Prog := link callSitesMain [sum]

theorem calls_valid : StructurallyValid count.body ∧ StructurallyValid callSitesMain ∧
    StructurallyValid sum.body :=
  ⟨checkStructuredCfgFast_sound _ (by decide +kernel), checkStructuredCfgFast_sound _ (by decide +kernel),
    checkStructuredCfgFast_sound _ (by decide +kernel)⟩

/-- In lane 0 register `r` ends as `a` and register 24 as 2, in lane 1 as `b` and 2. -/
def callResult (r : Id) (a b : Nat) (s : State 2) : Bool := s.core.ub.isNone && (!isDone s ||
  (reg s 0 r == some (u32 a) && reg s 1 r == some (u32 b) &&
    reg s 0 24 == some (u32 2) && reg s 1 24 == some (u32 2)))

/-- Lane 0 returns early. The first collective of `count` counts both lanes, the second lane 1 only,
which need not wait for lane 0 although that is still running. The collective after the call waits for both
lanes, which returned from different blocks. -/
theorem earlyReturn_all {tr : List Emit} {s : State 2}
    (h : Exec SSO env earlyReturn (start earlyReturn []) tr s) : callResult 20 2 3 s = true :=
  explored_all (fuel := 1000) (P := callResult 20 2 3) rfl (by decide +kernel) h

/-- The two arms call the same function, and yet its collective counts one lane in each: call sites are
different dynamic blocks. The common call after them counts both. -/
theorem callSites_all {tr : List Emit} {s : State 2}
    (h : Exec SSO env callSites (start callSites []) tr s) : callResult 23 1 1 s = true :=
  explored_all (fuel := 1000) (P := callResult 23 1 1) rfl (by decide +kernel) h

/-- Always take the first enabled choice. -/
def firstChoices {n : Nat} (pol : SimtStepPolicy) (prog : Prog) : Nat → State n → List (Choice n)
  | 0, _ => []
  | k + 1, s =>
    match (choices pol prog s).find? fun c => (step pol env prog s c).isSome with
    | none => []
    | some c => match step pol env prog s c with
      | none => []
      | some r => c :: firstChoices pol prog k r.1

/-- Neither switch gets stuck: they run to completion in lockstep, and hence under every model. -/
theorem fallThrough_complete :
    (∃ tr s, Exec Lockstep env fallThrough (start (n := 2) fallThrough []) tr s ∧ isDone s = true) ∧
    ∃ tr s, Exec Lockstep env fallToDefault (start (n := 2) fallToDefault []) tr s ∧ isDone s = true :=
  ⟨exec_of_schedule (P := isDone) (firstChoices Lockstep fallThrough 40 (start fallThrough [])) (by decide +kernel),
    exec_of_schedule (P := isDone) (firstChoices Lockstep fallToDefault 40 (start fallToDefault [])) (by decide +kernel)⟩

/-- Both programs run to completion under the strongest model, and hence under all. -/
theorem calls_complete : (∃ tr s, Exec CM env earlyReturn (start (n := 2) earlyReturn []) tr s ∧ isDone s = true) ∧
    ∃ tr s, Exec CM env callSites (start (n := 2) callSites []) tr s ∧ isDone s = true :=
  ⟨exec_of_schedule (P := isDone) (firstChoices CM earlyReturn 40 (start earlyReturn [])) (by decide +kernel),
    exec_of_schedule (P := isDone) (firstChoices CM callSites 40 (start callSites [])) (by decide +kernel)⟩

/-- `void f() { f(); }` -/
def recursive : Prog := link
  ⟨[{ label := 10, term := .return_, body := [.call none ⟨50, []⟩ []] }]⟩
  [⟨[], ⟨[{ label := 50, term := .return_, body := [.call none ⟨50, []⟩ []] }]⟩⟩]

/-- `uint* f() { uint x = 1; return &x; }` and `*f()` -/
def dangling : Prog := link
  ⟨[{ label := 10, term := .return_, body := [.call (some 20) ⟨50, []⟩ [], .variable 21 .function .u32 1,
      .store 21 3 {}, .load 22 20 {}] }]⟩
  [⟨[], ⟨[{ label := 50, term := .returnVal 60, body := [.variable 60 .function .u32 1, .store 60 3 {}] }]⟩⟩]

/-- Recursion is rejected, and a variable does not outlive its function, not even when the caller
declares another. -/
theorem call_teeth :
    (match runChoices (n := 1) SSO env recursive (List.replicate 4 (.lane 0 0)) (start recursive []) with
      | some r => r.1.core.ub == some .illTyped | none => false) = true ∧
    (match runChoices (n := 1) SSO env dangling (List.replicate 9 (.lane 0 0)) (start dangling []) with
      | some r => r.1.core.ub == some .outOfBoundsAccess | none => false) = true := by
  decide +kernel

#leanspv_verify_axioms divergentBarrier_valid
#leanspv_verify_axioms divergent_controlBarrier_ub
#leanspv_verify_axioms tangled_subgroupBarrier
#leanspv_verify_axioms partial_subgroup_barrier
#leanspv_verify_axioms uniform_controlBarrier_ok
#leanspv_verify_axioms case_literals
#leanspv_verify_axioms decoded_switch
#leanspv_verify_axioms switch_64bit
#leanspv_verify_axioms fallThrough_valid
#leanspv_verify_axioms fallThrough_reconverges
#leanspv_verify_axioms fallThrough_complete
#leanspv_verify_axioms calls_valid
#leanspv_verify_axioms earlyReturn_all
#leanspv_verify_axioms callSites_all
#leanspv_verify_axioms calls_complete
#leanspv_verify_axioms call_teeth

end LeanSpv.Simt.Litmus
