import LeanSpv.Memory.Decide

/-!
# Litmus notation and verdicts (`LeanSpv.Memory.Litmus.Notation`)

A litmus test is a list of threads whose loads carry the values they return, so one test outcome is one
event structure. `Allowed`, `Racy` and `Forbidden` are the verdicts of Dat3M and of the Khronos test
suite; `Forbidden` and `AlwaysRacy` quantify over every `rf` and `co`.
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core

/-! ## Notation

The names follow the Dat3M litmus syntax: `st.av.dv.sc0 x, 1` is `st (av := true) .device x 1`. -/

/-- A variable of a litmus test: a 32-bit word in a storage class (`sc0`, `sc1`). -/
structure Var where
  loc : MemLoc
  ref : Nat := 0

/-- `sc0`: a storage-buffer word, covered by `UniformMemory` semantics. -/
def sc0 (addr : Nat) : Var := ⟨⟨.storageBuffer, 0, addr⟩, 0⟩
/-- `sc1`: a workgroup (`shared`) word, covered by `WorkgroupMemory` semantics. -/
def sc1 (addr : Nat) : Var := ⟨⟨.workgroup, 0, addr⟩, 0⟩

/-- An instruction with the value it reads, and the reference it goes through. -/
structure Instr where
  kind  : EventKind
  scope : Scope
  sem   : MemSemMask
  priv  : Bool := false
  ref   : Nat := 0

instance : OrOp MemSemMask := ⟨fun a b => ⟨a.bits ||| b.bits⟩⟩

def flagIf (b : Bool) (m : MemSemMask) : MemSemMask := if b then m else .none

/-- Plain store; `av` is `MakePointerAvailable`. -/
def st (s : Scope) (x : Var) (v : UInt64) (av := false) (priv := false) : Instr :=
  ⟨.write x.loc 4 v false, s, flagIf av .makeAvailable, priv, x.ref⟩
/-- Plain load of the value `v`; `vis` is `MakePointerVisible`. -/
def ld (s : Scope) (x : Var) (v : UInt64) (vis := false) (priv := false) : Instr :=
  ⟨.read x.loc 4 v false, s, flagIf vis .makeVisible, priv, x.ref⟩
def stAtom (s : Scope) (x : Var) (v : UInt64) (sem : MemSemMask := .none) : Instr :=
  ⟨.write x.loc 4 v true, s, sem, false, x.ref⟩
def ldAtom (s : Scope) (x : Var) (v : UInt64) (sem : MemSemMask := .none) : Instr :=
  ⟨.read x.loc 4 v true, s, sem, false, x.ref⟩
/-- Atomic read-modify-write that reads `r` and writes `v`. -/
def rmw (s : Scope) (x : Var) (r v : UInt64) (sem : MemSemMask := .none) : Instr :=
  ⟨.rmw x.loc 4 r v, s, sem, false, x.ref⟩
def membar (s : Scope) (sem : MemSemMask) : Instr := ⟨.memoryBarrier, s, sem, false, 0⟩
/-- `OpControlBarrier` with execution scope `Workgroup` unless stated. -/
def cbar (id : Nat) (s : Scope) (sem : MemSemMask) (exec : Scope := .workgroup) : Instr :=
  ⟨.controlBarrier id exec, s, sem, false, 0⟩
def avDevice : Instr := ⟨.deviceAvail, .device, .none, false, 0⟩
def visDevice : Instr := ⟨.deviceVis, .device, .none, false, 0⟩

/-- A thread `P@sg s, wg w, qf q`. -/
def P (sg wg : Nat) (qf := 0) (lane := 0) : ThreadId := ⟨qf, wg, sg, lane⟩

def events : List (ThreadId × List Instr) → Nat → List MemEvent
  | [], _ => []
  | (t, is) :: ts, n => go t is n 0 ++ events ts (n + is.length)
where
  go (t : ThreadId) : List Instr → Nat → Nat → List MemEvent
    | [], _, _ => []
    | i :: is, n, p => ⟨n, t, p, i.kind, i.scope, i.sem, i.priv⟩ :: go t is (n + 1) (p + 1)

/-- The candidate execution of a litmus test. Events are numbered thread by thread. -/
def run (threads : List (ThreadId × List Instr)) (rf : List (List (Option Nat)) := []) (co : List Nat := [])
    (ssw : List (Nat × Nat) := []) (chains := true) (layout : Layout := .distinct) : Exec where
  events := (events threads 0).toArray
  rf := rf
  co := co
  refs := threads.flatMap fun t => t.2.map (·.ref)
  ssw := ssw
  chains := chains
  layout := layout

/-- An event that reads nothing. -/
def no : List (Option Nat) := []
/-- A word read from write `w`. -/
def frm (w : Nat) : List (Option Nat) := [some w, some w, some w, some w]
/-- A word read from initial memory. -/
def ini : List (Option Nat) := [none, none, none, none]

/-- The value written `1` in the source tests, with every byte non-zero. Each byte read then identifies
its source, which keeps the search over torn reads small. -/
def one : UInt64 := 0x01010101
/-- The value written `2` in the source tests. -/
def two : UInt64 := 0x02020202
/-- The value written `3` in the source tests. -/
def three : UInt64 := 0x03030303

/-! ### Semantics operands -/

def rel : MemSemMask := .release
def acq : MemSemMask := .acquire
def acqRel : MemSemMask := .acquireRelease
def semsc0 : MemSemMask := .uniformMemory
def semsc1 : MemSemMask := .workgroupMemory
def semav : MemSemMask := .makeAvailable
def semvis : MemSemMask := .makeVisible

/-! ## Verdicts -/

/-- The execution is consistent and race-free. -/
def Allowed (e : Exec) : Prop := VulkanConsistent e ∧ VulkanRaceFree e
/-- The execution is consistent and has a data race. -/
def Racy (e : Exec) : Prop := VulkanConsistent e ∧ HasDataRace e
/-- No `rf` and `co` make the outcome consistent. -/
def Forbidden (e : Exec) : Prop := ∀ rf co, ¬ VulkanConsistent (e.withWitness rf co)
/-- Every consistent execution with this outcome has a data race. -/
def AlwaysRacy (e : Exec) : Prop :=
  ∀ rf co, VulkanConsistent (e.withWitness rf co) → HasDataRace (e.withWitness rf co)
/-- Every consistent execution with this outcome is race-free. -/
def NeverRacy (e : Exec) : Prop :=
  ∀ rf co, VulkanConsistent (e.withWitness rf co) → VulkanRaceFree (e.withWitness rf co)
/-- The events do not form a legal execution. -/
def IllFormed (e : Exec) : Prop := ∀ rf co, ¬ (e.withWitness rf co).WellFormed

theorem Allowed.check {e : Exec} (h : checkVulkanExec e = true) : Allowed e := (checkVulkanExec_iff e).1 h
theorem Racy.check {e : Exec} (h : (checkConsistent e && !checkVulkanExec e) = true) : Racy e := by
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h
  have hc := (checkConsistent_iff e).1 h.1
  refine ⟨hc, Classical.byContradiction fun hr => h.2 ?_⟩
  exact (checkVulkanExec_iff e).2 ⟨hc, (raceFree_iff_not_hasDataRace e).2 hr⟩
theorem Forbidden.check {e : Exec} (h : e.checkForbidden = true) : Forbidden e := e.checkForbidden_sound h
theorem AlwaysRacy.check {e : Exec} (h : e.checkAll (fun e => !checkVulkanExec e) = true) :
    AlwaysRacy e := by
  intro rf co hc
  have := e.checkAll_sound h rf co hc
  rw [Bool.not_eq_true', Bool.eq_false_iff] at this
  exact Classical.byContradiction fun hr => this
    ((checkVulkanExec_iff _).2 ⟨hc, (raceFree_iff_not_hasDataRace _).2 hr⟩)
theorem NeverRacy.check {e : Exec}
    (h : e.checkAll (fun e => !checkConsistent e || checkVulkanExec e) = true) : NeverRacy e := by
  intro rf co hc
  have := e.checkAll_sound h rf co hc
  rw [(checkConsistent_iff _).2 hc] at this
  exact ((checkVulkanExec_iff _).1 (by simpa using this)).2
theorem IllFormed.check {e : Exec}
    (h : (!(List.range e.size).all fun i => semanticsOk (e.ev i)) = true) : IllFormed e := by
  intro rf co hwf
  have : ((List.range e.size).all fun i => semanticsOk (e.ev i)) = true :=
    List.all_eq_true.2 fun i hi => hwf.semantics i (List.mem_range.1 hi)
  rw [this] at h; cases h

/-- `litmus name : Verdict e` proves the verdict by kernel evaluation of the checker and gates the
theorem on the standard axioms. -/
macro (name := litmusCmd) d:(docComment)? "litmus " n:ident " : " t:term : command => do
  let thm ← `(command| $[$d:docComment]? theorem $n : $t := .check (by decide +kernel))
  let gate ← `(command| #leanspv_verify_axioms $n)
  return ⟨Lean.mkNullNode #[thm, gate]⟩

/-- `#tooth name : Verdict e` is `litmus` for a test that must fail: a race or a forbidden outcome. -/
macro (name := toothCmd) d:(docComment)? "#tooth " n:ident " : " t:term : command => do
  let thm ← `(command| $[$d:docComment]? theorem $n : $t := .check (by decide +kernel))
  let gate ← `(command| #leanspv_verify_axioms $n)
  return ⟨Lean.mkNullNode #[thm, gate]⟩

end LeanSpv.Memory.Litmus
