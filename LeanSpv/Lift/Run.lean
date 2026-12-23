import LeanSpv.Lift.LiftModule
import LeanSpv.Simt.Hierarchy

/-!
# Running lifted kernels (`LeanSpv.Lift.Run`)

`Simt.step` keeps registers in a list and threads in a function, which is right for proofs and too slow
for a compiled shader. The executor here keeps each lane's registers in a hash table and blocks in an
array, and shows the semantics (`execInstr`, `execTerm`, `Thread.phis`, `groupEval`) only the registers
an instruction names. `LeanSpv.Lift.RunSound` proves that a run of a workgroup that is one subgroup is an
`SSO` execution, and with several subgroups that each one's run up to a workgroup barrier is.

A workgroup runs one subgroup at a time until every subgroup has arrived at a workgroup barrier.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt

/-- The registers an instruction reads. -/
def Instr.uses : Instr → List Id
  | .undef _ | .variable .. | .controlBarrier .. | .memoryBarrier .. => []
  | .bin _ _ a b => [a, b]
  | .un _ _ a => [a]
  | .select _ c a b => [c, a, b]
  | .uMulExtended _ a b => [a, b]
  | .compositeConstruct _ xs => xs
  | .compositeExtract _ a _ => [a]
  | .accessChain _ b i => [b, i]
  | .ptrChain _ b _ is _ => b :: is.map (·.idx)
  | .arrayLength _ p _ _ => [p]
  | .bitFieldInsert _ a b c d => [a, b, c, d]
  | .bitFieldExtract _ _ a b c => [a, b, c]
  | .load _ p _ => [p]
  | .store p v _ => [p, v]
  | .atomicRmw _ p _ v _ => [p, v]
  | .atomicCompareExchange _ p v c _ _ => [p, v, c]
  | .loadComposite _ p _ _ | .convertPtrToU _ p _ => [p]
  | .storeComposite p v _ _ => [p, v]
  | .copyMemory d s _ _ _ => [d, s]
  | .copyObject _ a | .bitcast _ a _ | .convertUToPtr _ a _ => [a]
  | .compositeInsert _ x a _ => [x, a]
  | .vectorShuffle _ a b _ | .vectorExtractDynamic _ a b | .wide _ _ a b => [a, b]
  | .vectorInsertDynamic _ a x i => [a, x, i]
  | .call _ _ args => args
  | .group _ _ args => args

def termUses : Term → List Id
  | .branchCond c _ _ => [c]
  | .switch s _ _ => [s]
  | .returnVal v => [v]
  | _ => []

/-- A block with random access to its instructions. -/
structure FastBlock where
  block : Block Instr
  body  : Array Instr
  deriving Inhabited

abbrev FastProg := Std.HashMap Id FastBlock

/-- Blocks by label; of two blocks with one label the first counts, as in `Fn.block?`. -/
def FastProg.of (p : Prog) : FastProg :=
  p.blocks.foldl (fun m b => m.insertIfNew b.label ⟨b, b.body.toArray⟩) {}

/-- `Simt.Thread` with the registers in a table. -/
structure FastLane where
  running : Bool := true
  launched : Bool := true
  dyn     : Dyn
  pc      : Nat := 0
  prev    : Id := 0
  stack   : List Simt.Frame := []
  regs    : Std.HashMap Id Value
  priv    : Mem := []
  po      : Nat := 0
  calls   : List CallFrame := []
  retired : Nat := 0
  deriving Inhabited

namespace FastLane

/-- The lane as the semantics sees it, with only the registers `ids`. -/
def view (l : FastLane) (ids : List Id) : Thread :=
  { running := l.running, dyn := l.dyn, pc := l.pc, prev := l.prev, stack := l.stack, priv := l.priv,
    po := l.po, launched := l.launched, calls := l.calls, retired := l.retired, regs := ids.filterMap fun r => (l.regs[r]?).map (r, ·) }

/-- Add registers, the first of `new` taking precedence. -/
def define (m : Std.HashMap Id Value) (new : List (Id × Value)) : Std.HashMap Id Value :=
  new.foldr (fun p m => m.insert p.1 p.2) m

/-- Take over the state `th` reached from a view with `shown` registers. -/
def absorb (l : FastLane) (shown : Nat) (th : Thread) : FastLane :=
  { running := th.running, dyn := th.dyn, pc := th.pc, prev := th.prev, stack := th.stack, priv := th.priv,
    po := th.po, launched := th.launched, calls := th.calls, retired := th.retired, regs := define l.regs (th.regs.take (th.regs.length - shown)) }

/-- The values an `OpPhi` of a block entered from `prev` reads. -/
def phiUses (prev : Id) (ps : List Phi) : List Id :=
  ps.filterMap fun p => (p.incoming.find? (·.2 == prev)).map (·.1)

/-- One step of one lane: `Simt.laneExec` on a view. -/
def exec (p : FastProg) (l : FastLane) (mem : Mem) : Res (FastLane × Mem × List Proto) :=
  match p[l.dyn.label]? with
  | none => .ub .illTyped
  | some b => match l.pc with
    | 0 =>
      let th := l.view (phiUses l.prev b.block.phis)
      match th.phis b.block.phis with
      | .ub r => .ub r
      | .ok vs => .ok ({ l with regs := define l.regs vs, pc := l.pc + 1 }, mem, [])
    | k + 1 =>
      if h : k < b.body.size then
        let i := b.body[k]
        let th := l.view (Instr.uses i)
        match execInstr .sc 0 th mem i with
        | .ub r => .ub r
        | .ok (th', mem', ev) => .ok (l.absorb th.regs.length th', mem', ev)
      else if k = b.body.size then
        let th := l.view (termUses b.block.term)
        match execTerm th b.block with
        | .ub r => .ub r
        | .ok th' => .ok (l.absorb th.regs.length th', mem, [])
      else .ub .illTyped

/-- Is the lane at a subgroup instruction? -/
def atGroup (p : FastProg) (l : FastLane) : Option Instr :=
  match p[l.dyn.label]?, l.pc with
  | some b, k + 1 => match b.body[k]? with
    | some i => if i.cls = .subgroup then some i else none
    | none => none
  | _, _ => none

end FastLane

/-- A stuck or undefined execution. -/
structure RunError where
  subgroup : Nat := 0
  lane     : Nat := 0
  label    : Id := 0
  pc       : Nat := 0
  what     : String
  deriving Repr, Inhabited

instance : ToString RunError where
  toString e := s!"subgroup {e.subgroup}, lane {e.lane}, block {e.label}, instruction {e.pc}: {e.what}"

/-- Lanes of one subgroup, shared memory, steps taken, and events emitted (newest first). -/
structure FastState where
  lanes    : Array FastLane
  mem      : Mem
  barriers : Nat := 0
  steps    : Nat := 0
  deriving Inhabited

/-- Run one lane until it is done or at a subgroup instruction: the lane, shared memory, steps taken. -/
def laneLoop (p : FastProg) : Nat → FastLane → Mem → Nat → Except RunError (FastLane × Mem × Nat)
  | 0, _, _, _ => .error { what := "out of fuel" }
  | fuel + 1, l, mem, steps =>
    if !l.running || (l.atGroup p).isSome then .ok (l, mem, steps) else
      let label := l.dyn.label
      let pc := l.pc
      match l.exec p mem with
      | .ub r => .error { label, pc, what := s!"{repr r}" }
      | .ok (l', mem', ev) => laneLoop p fuel { l' with po := l'.po + ev.length } mem' (steps + 1)

/-- `laneLoop` on lane `t`. The lane leaves the array meanwhile, so that its register table is updated
in place. -/
def runLane (p : FastProg) (fuel t : Nat) (s : FastState) : Except RunError FastState :=
  if h : t < s.lanes.size then
    let l := s.lanes[t]
    let lanes := s.lanes.set t default
    match laneLoop p fuel l s.mem s.steps with
    | .error e => .error { e with lane := t }
    | .ok (l', mem, steps) => .ok { s with lanes := lanes.setIfInBounds t l', mem, steps }
  else .error { lane := t, what := "no such lane" }

def runLanesFast (p : FastProg) (fuel : Nat) : List Nat → FastState → Except RunError FastState
  | [], s => .ok s
  | t :: ts, s => do runLanesFast p fuel ts (← runLane p fuel t s)

/-- `Core.aligned` for the dynamic block and program counter of lane `t`. -/
def alignedFast (ls : Array FastLane) (d : Dyn) (pc : Nat) : Bool :=
  ls.all fun l => !l.running || if l.dyn = d then l.pc == pc else !(l.view []).mayReach d

/-- The first lane whose subgroup instruction may execute. -/
def readyLane (p : FastProg) (ls : Array FastLane) : Option (FastLane × Instr) :=
  ls.findSome? fun l => if !l.running then none else match l.atGroup p with
    | some i => if alignedFast ls l.dyn l.pc then some (l, i) else none
    | none => none

/-- The lanes at `(d, pc)` execute the subgroup instruction `i`. -/
def groupFast (s : FastState) (d : Dyn) (pc : Nat) (i : Instr) : Except RunError FastState :=
  let act (u : Fin s.lanes.size) : Bool :=
    s.lanes[u].running && s.lanes[u].dyn == d && s.lanes[u].pc == pc
  let err (u : Fin s.lanes.size) (r : UbReason) : RunError :=
    { lane := u, label := d.label, pc, what := s!"{repr r}" }
  match i with
  | .group r op args =>
    let argv := Array.ofFn fun u : Fin s.lanes.size => (s.lanes[u].view args).getAll args
    let vals (u : Fin s.lanes.size) : Res (List Value) := argv[u]'(by simp [argv])
    match (lanes act).findSome? fun u => (vals u).ub?.map (err u) with
    | some e => .error e
    | none =>
      let out := groupEval op act fun u => (vals u).getD []
      match (lanes act).findSome? fun u => (out u).ub?.map (err u) with
      | some e => .error e
      | none => .ok { s with
          steps := s.steps + 1
          lanes := Array.ofFn fun u : Fin s.lanes.size =>
            let l := s.lanes[u]
            if act u then { l with regs := l.regs.insert r ((out u).getD (.scalar .poison)), pc := l.pc + 1 }
            else l }
  | .controlBarrier exec _ _ =>
    if ({} : Env).needsAll exec && s.lanes.any fun l => l.launched && !(l.running && l.dyn == d && l.pc == pc) then
      .error { label := d.label, pc, what := s!"{repr UbReason.divergentBarrier}" }
    else .ok { s with
      steps := s.steps + 1
      barriers := s.barriers + 1
      lanes := s.lanes.map fun l =>
        if l.running && l.dyn == d && l.pc == pc then { l with pc := l.pc + 1, po := l.po + 1 } else l }
  | _ => .error { label := d.label, pc, what := "not a subgroup instruction" }

/-- Where a subgroup stops: finished, or with all running lanes at a workgroup barrier. -/
inductive Stop where
  | done
  | barrier (d : Dyn) (pc : Nat) (i : Instr)
  deriving Inhabited

/-- Run a subgroup until it stops. -/
def runSubgroup (p : FastProg) (laneFuel : Nat) : Nat → FastState → Except RunError (FastState × Stop)
  | 0, _ => .error { what := "out of fuel" }
  | fuel + 1, s => do
    let s ← runLanesFast p laneFuel (List.range s.lanes.size) s
    if s.lanes.all (!·.running) then return (s, .done)
    match readyLane p s.lanes with
    | none => .error { what := "deadlock: no subgroup instruction is reached by all lanes that may reach it" }
    | some (l, i) => match i with
      | .controlBarrier .workgroup _ _ => return (s, .barrier l.dyn l.pc i)
      | _ => runSubgroup p laneFuel fuel (← groupFast s l.dyn l.pc i)

/-- Run the subgroups of a workgroup, passing shared memory from one to the next, from barrier to
barrier. All subgroups must stop at the same dynamic instance of a barrier. -/
def runGroup (p : FastProg) (laneFuel : Nat) : Nat → List FastState → Mem → Except RunError (List FastState × Mem)
  | 0, _, _ => .error { what := "out of fuel" }
  | fuel + 1, sgs, mem => do
    let (stopped, mem) ← phase sgs 0 mem
    if stopped.all fun x => x.2 matches .done then return (stopped.map (·.1), mem)
    match stopped with
    | [] => return ([], mem)
    | (_, .done) :: _ => .error { what := "a subgroup finished while another waits at a workgroup barrier" }
    | (_, .barrier d pc i) :: _ =>
      let go (x : FastState × Stop) (n : Nat) : Except RunError FastState := match x.2 with
        | .done => .error { subgroup := n, what := "finished while another subgroup waits at a workgroup barrier" }
        | .barrier d' pc' _ =>
          if d' ≠ d ∨ pc' ≠ pc then
            .error { subgroup := n, label := d'.label, pc := pc', what := "waits at a different workgroup barrier" }
          else if x.1.lanes.any fun l => l.running && !(l.dyn == d && l.pc == pc) then
            .error { subgroup := n, label := d.label, pc, what := "a lane does not reach the workgroup barrier" }
          else groupFast x.1 d pc i
      runGroup p laneFuel fuel (← (stopped.zipIdx.mapM fun (x, n) => go x n)) mem
where
  phase : List FastState → Nat → Mem → Except RunError (List (FastState × Stop) × Mem)
    | [], _, mem => .ok ([], mem)
    | s :: ss, n, mem => do
      let (s', stop) ← (runSubgroup p laneFuel fuelPerPhase { s with mem }).mapError
        fun e => { e with subgroup := n }
      let (ss', mem) ← phase ss (n + 1) s'.mem
      return ((s', stop) :: ss', mem)
  fuelPerPhase : Nat := 1000000

/-- The lanes of subgroup `sg` at the start, with `base` holding the constants. -/
def LiftedKernel.startLanes (k : LiftedKernel) (sh : Shape) (base : Std.HashMap Id Value) (wg sg : Nat) :
    Array FastLane :=
  Array.ofFn fun t : Fin sh.sgSize =>
    { running := k.active sh sg t, launched := k.active sh sg t, dyn := .entry k.prog.entry
      regs := FastLane.define base (k.builtIns.map fun r =>
        (r.reg, .scalar (.u32 (BitVec.ofNat 32 (k.builtIn sh wg sg t r.var r.comp))))) }

/-- Run every workgroup in turn. Returns the final memory and the number of steps. -/
def LiftedKernel.run (k : LiftedKernel) (sh : Shape) (mem : Mem) : Except RunError (Mem × Nat) := do
  let p := FastProg.of k.prog
  let base : Std.HashMap Id Value := FastLane.define {} k.consts
  let n := sh.groups.1 * sh.groups.2.1 * sh.groups.2.2
  let shared := mem.filter (·.sc ≠ .workgroup)
  let locals := mem.filter (·.sc = .workgroup)
  let (mem, steps) ← (List.range n).foldlM (fun (mem, steps) wg => do
    let sgs := (List.range (k.numSubgroups sh)).map fun sg =>
      { mem, lanes := k.startLanes sh base wg sg : FastState }
    let (sgs, out) ← runGroup p 100000000 1000000 sgs (mem ++ locals)
    return (out.filter (·.sc ≠ .workgroup), steps + (sgs.map (·.steps)).sum)) (shared, 0)
  return (mem, steps)

end LeanSpv.Lift
