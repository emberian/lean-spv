import LeanSpv.Vulkan.Witness
import LeanSpv.Vulkan.AllReduce
import LeanSpv.Memory.Litmus.Notation

/-!
# Witnesses and counterexamples (`LeanSpv.Vulkan.Teeth`)

`exchange b` is the smallest kernel that communicates across subgroups: two invocations, each a subgroup of
its own, store to a shared word, execute `b`, and read each other's word.

* With `OpControlBarrier(Workgroup, Workgroup, AcquireRelease | WorkgroupMemory)` an execution exists
  (`exchange_exec`), and by the epoch theorem all are race-free.
* Without the barrier (`missing_barrier_races`), or with a barrier whose semantics leave out
  `WorkgroupMemory` (`missing_class_races`), there is a consistent execution with a data race.

`failed_cas_exec` is about `OpAtomicCompareExchange` with different semantics for its two outcomes.
-/

namespace LeanSpv.Vulkan.Teeth

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan.AllReduce

/-- Registers: 1 the invocation index, 2 the inputs, 3 the outputs, 4 the shared words, 5 the constant 1. -/
def exchange (b : List Instr) : Prog := ⟨[{ label := 100, term := .return_, body := [
  .accessChain 10 2 1, .load 11 10 plain, .accessChain 12 4 1, .store 12 11 ldsW] ++ b ++ [
  .bin 13 .bitwiseXor 1 5, .accessChain 14 4 13, .load 15 14 ldsR, .accessChain 16 3 1,
  .store 16 15 plain] }]⟩

def cell (v : BitVec 64) : Option (BitVec 64) := some v

/-- Two subgroups of one invocation, inputs 7 and 9. -/
def dispatch (b : List Instr) : Dispatch where
  prog := exchange b
  numWg := 1
  sgPerWg := 2
  sgSize := 1
  regs _ g _ := [(1, .scalar (.u32 (BitVec.ofNat 32 g))), (2, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)),
    (3, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩)), (4, .scalar (.ptr ⟨.workgroup, 0, 0, .u32⟩)),
    (5, .scalar (.u32 1))]
  mem := [.ofWords .storageBuffer 0 .u32 [cell 7, cell 9], .ofWords .storageBuffer 1 .u32 [cell 0, cell 0],
    .ofWords .workgroup 0 .u32 [none, none]]

def lane (vs : List Oracle) : List (Choice 1) := vs.map fun v => .collective 0 [(0, v)]

/-- Invocation `g` loads its input, and then the other's word. -/
def input (g : Nat) : Oracle := if g = 0 then 7 else 9

/-- The events: 0–3 host writes, 4 and 5 host operations; 6–10 and 11–15 the invocations (input, shared
store, barrier, shared load, output); 16 and 17 host operations; 18–21 host reads. -/
def good : Plan (dispatch [bar]) where
  choices _ g := lane [0, 0, input g, 0, 0] ++ [.group 0] ++ lane [0, 0, input (1 - g), 0, 0, 0]
  out l := if l.binding = 0 then if l.byteAddr = 0 then 7 else 9 else if l.byteAddr = 0 then 9 else 7
  rf := [[], [], [], [], [], [], from4 0, [], [], from4 12, [], from4 1, [], [], from4 7, [], [], [],
    from4 0, from4 1, from4 10, from4 15]
  co := [0, 1, 2, 3, 7, 12, 10, 15]

theorem good_allowed : Litmus.Allowed good.exec := .check (by decide +kernel)

/-- The exchange has an execution, which is race-free. -/
theorem exchange_exec : VulkanDispatchExec Lockstep (dispatch [bar]) good.runs good.exec ∧
    VulkanRaceFree good.exec :=
  ⟨Plan.sound (by decide +kernel) (by decide +kernel) good_allowed.1, good_allowed.2⟩

/-! ## Without synchronization -/

/-- The exchange without its barrier. Both invocations read the other's word before it is written, and
report whatever `Workgroup` memory held. -/
def missing : Plan (dispatch []) where
  choices _ g := lane [0, 0, input g, 0, 0, 0, 0, 0, 0, 0, 0]
  out l := if l.binding = 0 then if l.byteAddr = 0 then 7 else 9 else 0
  rf := [[], [], [], [], [], [], from4 0, [], init4, [], from4 1, [], init4, [], [], [],
    from4 0, from4 1, from4 9, from4 13]
  co := [0, 1, 2, 3, 7, 11, 9, 13]

theorem missing_racy : Litmus.Racy missing.exec := .check (by decide +kernel)

/-- **`#tooth`: without the barrier there is a consistent execution with a data race**, and it gives a wrong
answer. -/
theorem missing_barrier_races : VulkanDispatchExec Lockstep (dispatch []) missing.runs missing.exec ∧
    HasDataRace missing.exec ∧ missing.runs.out ⟨.storageBuffer, 1, 0⟩ ≠ 9 :=
  ⟨Plan.sound (by decide +kernel) (by decide +kernel) missing_racy.1, missing_racy.2, by decide⟩

/-- `AcquireRelease | UniformMemory`: a barrier that orders buffers but not shared variables. -/
def wrongClass : Instr := .controlBarrier .workgroup .workgroup ⟨0x48⟩

/-- The barrier executes, and still invocation 1 misses the word that invocation 0 stored before it. -/
def stale : Plan (dispatch [wrongClass]) where
  choices _ g := lane [0, 0, input g, 0, 0] ++ [.group 0] ++
    lane [0, 0, if g = 0 then 9 else 0, 0, 0, 0]
  out l := if l.binding = 0 then if l.byteAddr = 0 then 7 else 9 else if l.byteAddr = 0 then 9 else 0
  rf := [[], [], [], [], [], [], from4 0, [], [], from4 12, [], from4 1, [], [], init4, [], [], [],
    from4 0, from4 1, from4 10, from4 15]
  co := [0, 1, 2, 3, 7, 12, 10, 15]

theorem stale_racy : Litmus.Racy stale.exec := .check (by decide +kernel)

/-- **`#tooth`: a barrier without `WorkgroupMemory` semantics does not help.** All invocations meet at it,
and there is a consistent execution with a data race in which a store before it is not seen after it. -/
theorem missing_class_races : VulkanDispatchExec Lockstep (dispatch [wrongClass]) stale.runs stale.exec ∧
    HasDataRace stale.exec ∧ stale.runs.out ⟨.storageBuffer, 1, 4⟩ ≠ 7 :=
  ⟨Plan.sound (by decide +kernel) (by decide +kernel) stale_racy.1, stale_racy.2, by decide⟩

/-- The epoch theorem does not apply to it: the barrier does not cover the class the invocations share. -/
theorem wrongClass_not_covering :
    allInstrs (dispatch [wrongClass]).prog (Instr.barrierHas SemClass.workgroup.flag) = false := by decide

/-! ## A compare-exchange that fails -/

/-- `Release | UniformMemory`, for the case that the exchange takes place. -/
def release : Access := { atomic := true, scope := .device, sem := ⟨0x44⟩ }
/-- `Relaxed`, for the case that it does not. -/
def relaxed : Access := { atomic := true, scope := .device }

/-- `OpAtomicCompareExchange %p Device Release|UniformMemory Relaxed 9 0` by one invocation, on a word the host set
to 5. The lane then stores what it got. -/
def casDispatch (neq : Access) : Dispatch where
  prog := ⟨[{ label := 100, term := .return_, body := [.atomicCompareExchange 10 1 3 4 release neq, .store 2 10 plain] }]⟩
  numWg := 1
  sgPerWg := 1
  sgSize := 1
  regs _ _ _ := [(1, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (2, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩)),
    (3, .scalar (.u32 9)), (4, .scalar (.u32 0))]
  mem := [.ofWords .storageBuffer 0 .u32 [cell 5], .ofWords .storageBuffer 1 .u32 [cell 0]]

/-- The events: 0 and 1 host writes, 2 and 3 host operations; 4 the read of the failed exchange, 5 the store; 6 and 7
host operations, 8 and 9 host reads. -/
def cas (neq : Access) : Plan (casDispatch neq) where
  choices _ _ := lane [0, 5, 0, 0]
  out _ := 5
  rf := [[], [], [], [], from4 0, [], [], [], from4 0, from4 5]
  co := [0, 1, 5]

theorem cas_allowed : Litmus.Allowed (cas relaxed).exec := .check (by decide +kernel)

/-- **A release exchange that fails is an atomic read with the semantics `Unequal`**: under every subgroup model there
is a consistent execution in which it returns 5 and leaves the word alone. -/
theorem failed_cas_exec (pol : SimtStepPolicy) :
    (cas relaxed).exec.events.toList.all semanticsOk = true ∧
    ∃ R, (∀ l, R.out l = 5) ∧ VulkanDispatchExec pol (casDispatch relaxed) R (cas relaxed).exec :=
  let ⟨R, _, _, h, he⟩ := Plan.sound_all (P := cas relaxed) (by decide +kernel) (by decide +kernel) cas_allowed.1 pol
  ⟨by decide +kernel, R, fun _ => by rw [h]; rfl, he⟩

/-- **`#tooth`: `Release` has no place on it.** With the semantics of the successful exchange the event is not well-formed
and the graph is no execution. -/
theorem failed_cas_release : ¬ VulkanConsistent (cas release).exec := fun h => by
  have := h.wf.semantics 4 (by decide +kernel)
  revert this; decide +kernel

#leanspv_verify_axioms failed_cas_exec
#leanspv_verify_axioms failed_cas_release
#leanspv_verify_axioms exchange_exec
#leanspv_verify_axioms missing_barrier_races
#leanspv_verify_axioms missing_class_races

end LeanSpv.Vulkan.Teeth
