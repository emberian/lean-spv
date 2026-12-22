import LeanSpv.Simt.SubgroupOps
import LeanSpv.Cfg.Dominance

/-!
# SIMT-Step operational semantics (`LeanSpv.Simt.SimtStep`)

Chen, Rehman, Martínez & Sorensen, "SIMT-Step Execution: A Flexible Operational Semantics for GPU
Subgroup Behavior" (PLDI 2026), for one subgroup of `n` lanes running a SPIR-V compute shader.

**Dynamic blocks.** The TLA+ model allocates dynamic blocks with a counter and stores for each one
the threads that execute it and the threads that still might (`unknownSet`). Here a dynamic block
is named by how it was reached (`Dyn`): from its parent (`step`), or as the reconvergence point of a
header instance (`merge`, `cont`). Lanes that take the same branch out of the same dynamic block
compute the same name, so sharing needs no allocation, and both thread sets are functions of the lane
states: the lanes in `d` are those whose `dyn` is `d`, and the unknown lanes are those for which
`mayReach` holds. `participants_stable` proves that estimate sound: once no running lane may still
reach `d`, no lane ever enters it again.

**Reconvergence.** A header pushes a `Frame` naming its merge block (and, for loops, the continue
target of the current iteration). Branching to a label on the stack pops to that frame. A loop header
reached through its back edge finds its own frame on top and keeps it, so lanes leaving in different
iterations meet in one dynamic merge block, while each iteration has its own continue instance.

**Modes.** A `SimtStepPolicy` assigns each instruction class a `Mode`. Subgroup instructions are
always collective. `CM`, `SM`, `SCF`, `SSO` are the direct models of Table 1.

**Choices and events.** `step` is a function of the state and a `Choice`: which lane or group moves,
the serialization order inside a collective step, and the value an atomic or plain load returns when
memory is `MemMode.free`. Each step emits the memory and barrier events it performs; `toGraph` numbers
them as `LeanSpv.Core.MemEvent`. Under `MemMode.sc` loads read the interleaved memory; under `.free`
they return the oracle's value, and the emitted graph is a candidate for an axiomatic model to judge.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

/-! ## Programs -/

/-- Memory operands of an access: atomicity, memory scope, memory semantics, and whether the access
lacks `NonPrivatePointer`. -/
structure Access where
  atomic : Bool := false
  scope  : Scope := .queueFamily
  sem    : MemSemMask := .none
  isPriv : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `OpAtomicIAdd`, `OpAtomicISub`, `OpAtomicExchange`, … -/
inductive RmwOp where
  | iAdd | iSub | exchange | uMin | uMax | and | or | xor
  deriving DecidableEq, Repr, Inhabited

def RmwOp.eval {w : Nat} (op : RmwOp) (old v : BitVec w) : BitVec w := match op with
  | .iAdd => old + v
  | .iSub => old - v
  | .exchange => v
  | .uMin => if old ≤ v then old else v
  | .uMax => if old ≤ v then v else old
  | .and => old &&& v
  | .or => old ||| v
  | .xor => old ^^^ v

/-- One index of an access chain: the register holding it, the distance between elements in bytes, and
the number of elements when the type fixes it. -/
structure PtrIndex where
  idx    : Id
  stride : Nat
  bound  : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Non-terminator instructions. The first field of a producing instruction is its result `<id>`;
operands are `<id>`s, with constants and built-ins preloaded in the register file. -/
inductive Instr where
  | undef (r : Id)
  /-- `OpVariable` in storage class `Function` or `Private`: a fresh uninitialized array. -/
  | variable (r : Id) (sc : StorageClass) (ty : ElemTy) (count : Nat)
  | bin (r : Id) (op : BinOp) (a b : Id)
  | un (r : Id) (op : UnOp) (a : Id)
  | select (r c a b : Id)
  | uMulExtended (r a b : Id)
  | compositeConstruct (r : Id) (xs : List Id)
  | compositeExtract (r a : Id) (index : Nat)
  /-- `OpAccessChain` into a runtime array: `&base[index]`. -/
  | accessChain (r base index : Id)
  /-- `OpAccessChain` through structures and nested arrays: `base + offset + Σ stride * index` bytes,
  each index within its bound. -/
  | ptrChain (r base : Id) (offset : Nat) (indices : List PtrIndex)
  /-- `OpArrayLength` of the runtime array that starts `offset` bytes after `p`. -/
  | arrayLength (r p : Id) (offset stride : Nat)
  | bitFieldInsert (r base insert offset count : Id)
  | bitFieldExtract (r : Id) (signed : Bool) (base offset count : Id)
  | load (r p : Id) (acc : Access)
  | store (p v : Id) (acc : Access)
  | atomicRmw (r p : Id) (op : RmwOp) (v : Id) (acc : Access)
  | atomicCompareExchange (r p v comparator : Id) (acc : Access)
  | group (r : Id) (op : GroupInstr) (args : List Id)
  | controlBarrier (exec mem : Scope) (sem : MemSemMask)
  | memoryBarrier (scope : Scope) (sem : MemSemMask)
  deriving DecidableEq, Repr, Inhabited

abbrev Prog := Fn Instr

/-! ## Instruction classes and policies -/

/-- The instruction classes Table 1 distinguishes. `control` is labels and terminators. -/
inductive Class where
  | control | memory | subgroup | local_
  deriving DecidableEq, Repr, Inhabited

inductive Mode where
  /-- All active lanes align and execute as one step. -/
  | collective
  /-- All active lanes align, then each executes on its own. -/
  | synchronous
  /-- Each lane executes on its own. -/
  | independent
  deriving DecidableEq, Repr, Inhabited

/-- May a lane in this mode step on its own, given whether its instruction instance has synced? -/
def Mode.laneOk : Mode → Bool → Bool
  | .independent, _ => true
  | .synchronous, synced => synced
  | .collective, _ => false

structure SimtStepPolicy where
  control : Mode
  memory  : Mode
  local_  : Mode := .independent
  deriving DecidableEq, Repr, Inhabited

/-- Subgroup instructions are collective in every direct model. -/
def SimtStepPolicy.mode (p : SimtStepPolicy) : Class → Mode
  | .control => p.control
  | .memory => p.memory
  | .local_ => p.local_
  | .subgroup => .collective

/-- Collective Memory: memory, subgroup operations, branches and labels are collective. -/
def CM : SimtStepPolicy := { control := .collective, memory := .collective }
/-- Synchronous Memory: memory is synchronous but not collective. -/
def SM : SimtStepPolicy := { control := .collective, memory := .synchronous }
/-- Synchronous Control Flow: lanes synchronize on entering and leaving basic blocks. -/
def SCF : SimtStepPolicy := { control := .collective, memory := .independent }
/-- Synchronous Subgroup Operations: only subgroup operations synchronize. -/
def SSO : SimtStepPolicy := { control := .independent, memory := .independent }

def Instr.cls : Instr → Class
  | .load .. | .store .. | .atomicRmw .. | .atomicCompareExchange .. | .memoryBarrier .. => .memory
  | .group .. | .controlBarrier .. => .subgroup
  | _ => .local_

/-! ## Dynamic blocks -/

/-- The name of a dynamic block. -/
inductive Dyn where
  | entry (label : Id)
  /-- Reached by branching to `label` from `parent`. -/
  | step (parent : Dyn) (label : Id)
  /-- The merge block of the construct opened by the header instance `header`. -/
  | merge (header : Dyn) (label : Id)
  /-- The continue target of the loop iteration whose header instance is `iter`. -/
  | cont (iter : Dyn) (label : Id)
  deriving DecidableEq, Repr, Inhabited

def Dyn.label : Dyn → Id
  | .entry l | .step _ l | .merge _ l | .cont _ l => l

/-- An open construct of a lane. -/
structure Frame where
  header     : Dyn
  mergeLabel : Id
  /-- Continue target and header instance of the current iteration, until the lane reaches it. -/
  cont       : Option (Id × Dyn) := none
  deriving DecidableEq, Repr, Inhabited

/-- Open the construct a header block declares. A loop header whose own frame is on top was reached
through its back edge. -/
def openFrame (d : Dyn) : MergeAnn → List Frame → List Frame
  | .none, fs => fs
  | .selectionMerge m, fs => ⟨d, m, none⟩ :: fs
  | .loopMerge m c, [] => [⟨d, m, some (c, d)⟩]
  | .loopMerge m c, f :: fs =>
    if f.mergeLabel = m then { f with cont := some (c, d) } :: fs
    else ⟨d, m, some (c, d)⟩ :: f :: fs

/-- The innermost open construct for which `l` is the merge block or the continue target. -/
def reconverge (l : Id) : List Frame → Option (Dyn × List Frame)
  | [] => none
  | f :: fs =>
    if f.mergeLabel = l then some (.merge f.header l, fs)
    else match f.cont with
      | some (c, it) => if c = l then some (.cont it l, { f with cont := none } :: fs)
        else reconverge l fs
      | none => reconverge l fs

/-- Destination of a branch to `l` out of a block instance `d` with merge annotation `m`. -/
def branchTo (d : Dyn) (m : MergeAnn) (fs : List Frame) (l : Id) : Dyn × List Frame :=
  (reconverge l (openFrame d m fs)).getD (.step d l, openFrame d m fs)

/-- May a lane that is in `e` with open constructs `fs` still enter the dynamic block (argument)?
This is membership in the paper's unknown set `U`. -/
def mayReach (e : Dyn) (fs : List Frame) : Dyn → Bool
  | .entry _ => false
  | .step p _ => e == p || mayReach e fs p
  | .merge h l => e == h || mayReach e fs h || fs.any fun f => f.header == h && f.mergeLabel == l
  | .cont it l => e == it || mayReach e fs it || fs.any fun f => f.cont == some (l, it)

/-! ## Lane and machine states -/

/-- `σ_t`: program counter, dynamic block, registers, plus the lane's merge stack, the block it came
from (for `OpPhi`), its own variables, and its number of events so far. `pc = 0` is the label. -/
structure Thread where
  running : Bool := true
  dyn     : Dyn
  pc      : Nat := 0
  prev    : Id := 0
  stack   : List Frame := []
  regs    : List (Id × Value)
  priv    : Mem := []
  po      : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The state the four models have in common. -/
structure Core (n : Nat) where
  threads  : Fin n → Thread
  mem      : Mem
  /-- Number of control-barrier instances executed. -/
  barriers : Nat := 0
  /-- Set when undefined behaviour occurred; nothing runs afterwards. -/
  ub       : Option UbReason := none

/-- `synced` holds the `(dynamic block, pc)` pairs of synchronous instructions whose lanes have
aligned (`sis`). Instances never repeat, so entries are not reset. -/
structure State (n : Nat) where
  core   : Core n
  synced : List (Dyn × Nat) := []

inductive MemMode where
  /-- Loads read the interleaved memory. -/
  | sc
  /-- Loads return the value supplied by the choice. -/
  | free
  deriving DecidableEq, Repr, Inhabited

/-- Everything fixed during a run except the policy: the memory mode and the subgroup's position. -/
structure Env where
  memMode : MemMode := .sc
  queueFamily : Nat := 0
  workgroup : Nat := 0
  subgroup : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def Env.tid (env : Env) (lane : Nat) : ThreadId :=
  ⟨env.queueFamily, env.workgroup, env.subgroup, lane⟩

/-- An event as a step emits it; `toGraph` adds the global number. -/
structure Emit where
  thread   : ThreadId
  poIndex  : Nat
  kind     : EventKind
  memScope : Scope
  memSem   : MemSemMask
  isPriv   : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The candidate event graph of an execution. -/
def toGraph (tr : List Emit) : Array MemEvent :=
  (tr.zipIdx.map fun (e, i) =>
    { eid := i, thread := e.thread, poIndex := e.poIndex, kind := e.kind, memScope := e.memScope,
      memSem := e.memSem, isPriv := e.isPriv : MemEvent }).toArray

/-! ## Executing one lane -/

/-- What a program counter points at. -/
inductive Site where
  | label (b : Block Instr)
  | instr (b : Block Instr) (i : Instr)
  | term (b : Block Instr)
  deriving Repr

def siteAt (prog : Prog) (l : Id) (pc : Nat) : Option Site :=
  match prog.block? l with
  | none => none
  | some b => match pc with
    | 0 => some (.label b)
    | k + 1 => match b.body[k]? with
      | some i => some (.instr b i)
      | none => if k = b.body.length then some (.term b) else none

def classAt (prog : Prog) (l : Id) (pc : Nat) : Class := match siteAt prog l pc with
  | some (.label _) | some (.term _) => .control
  | some (.instr _ i) => i.cls
  | none => .local_

namespace Thread

def get (th : Thread) (r : Id) : Res Value := Res.ofOption .illTyped (th.regs.lookup r)
def getS (th : Thread) (r : Id) : Res Scalar := do (← th.get r).asScalar

/-- Bind a result and advance. -/
def def_ (th : Thread) (r : Id) (v : Value) : Thread :=
  { th with regs := (r, v) :: th.regs, pc := th.pc + 1 }

def getAll (th : Thread) : List Id → Res (List Value)
  | [] => .ok []
  | r :: rs => do
    let v ← th.get r
    let vs ← th.getAll rs
    .ok (v :: vs)

/-- Leave block `b` for label `l`. -/
def goto (th : Thread) (b : Block Instr) (l : Id) : Thread :=
  let t := branchTo th.dyn b.merge th.stack l
  { th with dyn := t.1, stack := t.2, pc := 0, prev := b.label }

/-- All `OpPhi`s of a block read their operands before any is bound. -/
def phis (th : Thread) : List Phi → Res (List (Id × Value))
  | [] => .ok []
  | p :: ps => do
    let src ← Res.ofOption .illTyped (p.incoming.find? (·.2 == th.prev))
    let v ← th.get src.1
    let vs ← th.phis ps
    .ok ((p.result, v) :: vs)

end Thread

/-- An access-chain index as a number. Negative signed indices are out of any bound. -/
def Scalar.asIndex : Scalar → Res Nat
  | .u32 v => .ok v.toNat
  | .u64 v => .ok v.toNat
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- Byte offset an access chain reaches from `off`. -/
def Thread.chain (th : Thread) : List PtrIndex → Nat → Res Nat
  | [], off => .ok off
  | x :: xs, off => do
    let i ← (← th.getS x.idx).asIndex
    if x.bound.all (i < ·) then th.chain xs (off + x.stride * i) else .ub .outOfBoundsAccess

/-- An access performed by an instruction, before thread and position are attached. -/
abbrev Proto := EventKind × Access

/-- Load through `p`: the value, from the lane's own memory, shared memory or the oracle. -/
def loadCell (mode : MemMode) (rv : BitVec 64) (th : Thread) (mem : Mem) (p : Ptr) :
    Res (BitVec 64) :=
  if p.isPrivate then th.priv.read p
  else match mode with
    | .sc => mem.read p
    | .free => do
      let _ ← mem.resolve p
      .ok (match p.ty with | .u32 => (rv.setWidth 32).setWidth 64 | .u64 => rv)

def readEvent (p : Ptr) (v : BitVec 64) (acc : Access) : Option Proto :=
  if p.isPrivate then none else some (.read p.loc p.ty.bytes ⟨v⟩ acc.atomic, acc)

/-- Store `v` through `p`; returns the lane's memory and the shared memory. -/
def storeCell (th : Thread) (mem : Mem) (p : Ptr) (v : BitVec 64) : Res (Mem × Mem) :=
  if p.isPrivate then do .ok (← th.priv.write p v, mem)
  else do .ok (th.priv, ← mem.write p v)

def writeEvent (p : Ptr) (v : BitVec 64) (acc : Access) : Option Proto :=
  if p.isPrivate then none else some (.write p.loc p.ty.bytes ⟨v⟩ acc.atomic, acc)

/-- Execute one non-group instruction for one lane. -/
def execInstr (mode : MemMode) (rv : BitVec 64) (th : Thread) (mem : Mem) :
    Instr → Res (Thread × Mem × Option Proto)
  | .undef r => .ok (th.def_ r (.scalar .poison), mem, none)
  | .variable r sc ty count =>
    if sc = .function ∨ sc = .private_ then
      let b := th.priv.length
      let buf : Buffer := ⟨sc, b, ty, List.replicate count none⟩
      .ok ({ th with priv := th.priv ++ [buf] }.def_ r
        (.scalar (.ptr ⟨sc, b, 0, ty⟩)), mem, none)
    else .ub .illTyped
  | .bin r op a b => do .ok (th.def_ r (← Value.bin op (← th.get a) (← th.get b)), mem, none)
  | .un r op a => do .ok (th.def_ r (← Value.un op (← th.get a)), mem, none)
  | .select r c a b => do
    let c ← (← th.getS c).asBool
    .ok (th.def_ r (← th.get (if c then a else b)), mem, none)
  | .uMulExtended r a b => do
    .ok (th.def_ r (← evalUMulExtended (← th.getS a) (← th.getS b)), mem, none)
  | .compositeConstruct r xs => do
    .ok (th.def_ r (.comp (← mapScalars (← th.getAll xs))), mem, none)
  | .compositeExtract r a i => do
    let .comp xs ← th.get a | .ub .illTyped
    .ok (th.def_ r (.scalar (← Res.ofOption .illTyped xs[i]?)), mem, none)
  | .accessChain r base index => do
    let p ← (← th.getS base).asPtr
    let i ← (← th.getS index).asU32
    .ok (th.def_ r (.scalar (.ptr { p with offset := p.offset + p.ty.bytes * i.toNat })), mem, none)
  | .ptrChain r base offset indices => do
    let p ← (← th.getS base).asPtr
    let off ← th.chain indices (p.offset + offset)
    .ok (th.def_ r (.scalar (.ptr { p with offset := off })), mem, none)
  | .arrayLength r p offset stride => do
    let p ← (← th.getS p).asPtr
    let b ← Res.ofOption .outOfBoundsAccess (mem.find? (Mem.isAt p))
    let n := (b.cells.length * b.ty.bytes - (p.offset + offset)) / stride
    .ok (th.def_ r (.scalar (.u32 (BitVec.ofNat 32 n))), mem, none)
  | .bitFieldInsert r base ins offset count => do
    let v ← evalBitFieldInsert (← th.getS base) (← th.getS ins) (← th.getS offset) (← th.getS count)
    .ok (th.def_ r (.scalar v), mem, none)
  | .bitFieldExtract r signed base offset count => do
    let v ← evalBitFieldExtract signed (← th.getS base) (← th.getS offset) (← th.getS count)
    .ok (th.def_ r (.scalar v), mem, none)
  | .load r p acc => do
    let p ← (← th.getS p).asPtr
    let v ← loadCell mode rv th mem p
    .ok (th.def_ r (.scalar (.ofCell p.ty v)), mem, readEvent p v acc)
  | .store p v acc => do
    let p ← (← th.getS p).asPtr
    let v ← (← th.getS v).toCell p.ty
    let ms ← storeCell th mem p v
    .ok ({ th with priv := ms.1, pc := th.pc + 1 }, ms.2, writeEvent p v acc)
  | .atomicRmw r p op v acc => do
    let p ← (← th.getS p).asPtr
    let v ← (← th.getS v).toCell p.ty
    let old ← loadCell mode rv th mem p
    let new : BitVec 64 := match p.ty with
      | .u32 => (op.eval (old.setWidth 32) (v.setWidth 32)).setWidth 64
      | .u64 => op.eval old v
    let ms ← storeCell th mem p new
    .ok ({ th with priv := ms.1 }.def_ r (.scalar (.ofCell p.ty old)), ms.2,
      if p.isPrivate then none else some (.rmw p.loc p.ty.bytes ⟨old⟩ ⟨new⟩, acc))
  | .atomicCompareExchange r p v cmp acc => do
    let p ← (← th.getS p).asPtr
    let v ← (← th.getS v).toCell p.ty
    let cmp ← (← th.getS cmp).toCell p.ty
    let old ← loadCell mode rv th mem p
    if old = cmp then
      let ms ← storeCell th mem p v
      .ok ({ th with priv := ms.1 }.def_ r (.scalar (.ofCell p.ty old)), ms.2,
        if p.isPrivate then none else some (.rmw p.loc p.ty.bytes ⟨old⟩ ⟨v⟩, acc))
    else .ok (th.def_ r (.scalar (.ofCell p.ty old)), mem, readEvent p old acc)
  | .memoryBarrier scope sem =>
    .ok ({ th with pc := th.pc + 1 }, mem, some (.memoryBarrier, { scope, sem }))
  | .group .. | .controlBarrier .. => .ub .illTyped
where
  mapScalars : List Value → Res (List Scalar)
    | [] => .ok []
    | v :: vs => do
      let s ← v.asScalar
      let ss ← mapScalars vs
      .ok (s :: ss)

/-- Execute the terminator of `b`. -/
def execTerm (th : Thread) (b : Block Instr) : Res Thread := match b.term with
  | .branch l => .ok (th.goto b l)
  | .branchCond c t f => do
    let c ← (← th.getS c).asBool
    .ok (th.goto b (if c then t else f))
  | .switch s d cs => do
    let v ← (← th.getS s).asU32
    .ok (th.goto b (match cs.find? (·.1.toBitVec == v) with | some c => c.2 | none => d))
  | .return_ => .ok { th with running := false }
  | .unreachable => .ub .unreachable

/-- Execute the site one lane is at. -/
def laneExec (prog : Prog) (mode : MemMode) (rv : BitVec 64) (th : Thread) (mem : Mem) :
    Res (Thread × Mem × Option Proto) := match siteAt prog th.dyn.label th.pc with
  | some (.label b) => do
    let vs ← th.phis b.phis
    .ok ({ th with regs := vs ++ th.regs, pc := th.pc + 1 }, mem, none)
  | some (.instr _ i) => execInstr mode rv th mem i
  | some (.term b) => do .ok (← execTerm th b, mem, none)
  | none => .ub .illTyped

/-! ## Steps -/

section
variable {n : Nat}

def setLane (f : Fin n → Thread) (t : Fin n) (th : Thread) : Fin n → Thread :=
  fun u => if u = t then th else f u

/-- One lane executes its instruction. -/
def laneStep (env : Env) (prog : Prog) (t : Fin n) (rv : BitVec 64) (c : Core n) :
    Core n × List Emit :=
  match laneExec prog env.memMode rv (c.threads t) c.mem with
  | .ub r => ({ c with ub := some r }, [])
  | .ok (th, mem, none) => ({ c with threads := setLane c.threads t th, mem }, [])
  | .ok (th, mem, some (kind, acc)) =>
    ({ c with threads := setLane c.threads t { th with po := th.po + 1 }, mem },
      [{ thread := env.tid t, poIndex := (c.threads t).po, kind, memScope := acc.scope,
         memSem := acc.sem, isPriv := acc.isPriv }])

/-- The lanes execute one after another, without anything in between. -/
def runLanes (env : Env) (prog : Prog) :
    List (Fin n × BitVec 64) → Core n → Core n × List Emit
  | [], c => (c, [])
  | (t, rv) :: o, c =>
    if c.ub.isSome then (c, [])
    else
      let r := laneStep env prog t rv c
      let r' := runLanes env prog o r.1
      (r'.1, r.2 ++ r'.2)

/-- Lane `u` is in dynamic block `d` at `k`. -/
def Core.atSite (c : Core n) (d : Dyn) (k : Nat) (u : Fin n) : Bool :=
  (c.threads u).running && (c.threads u).dyn == d && (c.threads u).pc == k

/-- `Align`: every lane in `d` is at `k`, and no running lane may still enter `d`. -/
def Core.aligned (c : Core n) (d : Dyn) (k : Nat) : Bool :=
  (List.finRange n).all fun u =>
    !(c.threads u).running ||
      if (c.threads u).dyn = d then (c.threads u).pc == k
      else !mayReach (c.threads u).dyn (c.threads u).stack d

/-- The first undefined behaviour among the lanes in `ls`. -/
def firstUb {α : Type} (f : Fin n → Res α) (ls : List (Fin n)) : Option UbReason :=
  ls.findSome? fun u => (f u).ub?

def Res.getD {α : Type} (d : α) : Res α → α
  | .ok a => a
  | .ub _ => d

/-- The active lanes execute a subgroup instruction together. -/
def groupStep (env : Env) (i : Instr) (act : Fin n → Bool) (c : Core n) : Core n × List Emit :=
  match i with
  | .group r op args =>
    let vals := fun u => (c.threads u).getAll args
    let out := groupEval op act fun u => (vals u).getD []
    match firstUb vals (lanes act) with
    | some r => ({ c with ub := some r }, [])
    | none => match firstUb out (lanes act) with
      | some r => ({ c with ub := some r }, [])
      | none =>
        let threads := fun (u : Fin n) =>
          if act u = true then (c.threads u).def_ r ((out u).getD (.scalar .poison))
          else c.threads u
        ({ c with threads }, [])
  | .controlBarrier exec mem sem =>
    let threads := fun (u : Fin n) =>
      if act u = true then { c.threads u with pc := (c.threads u).pc + 1, po := (c.threads u).po + 1 }
      else c.threads u
    ({ c with threads, barriers := c.barriers + 1 },
      (lanes act).map fun (u : Fin n) =>
        { thread := env.tid u, poIndex := (c.threads u).po,
          kind := .controlBarrier c.barriers exec, memScope := mem, memSem := sem })
  | _ => ({ c with ub := some .illTyped }, [])

end

/-- `l` is a rearrangement of `l'`. -/
def isPermOf {α : Type} [BEq α] : List α → List α → Bool
  | [], l' => l'.isEmpty
  | a :: l, l' => l'.contains a && isPermOf l (l'.erase a)

theorem isPermOf_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l l' : List α}, isPermOf l l' = true ↔ l.Perm l'
  | [], l' => by simp [isPermOf]
  | a :: l, l' => by
    simp [isPermOf, List.cons_perm_iff_perm_erase, isPermOf_iff (l := l)]

/-- The scheduler's and memory's nondeterminism for one step. -/
inductive Choice (n : Nat) where
  /-- Lane `t` executes on its own (`T-Local`, `T-Load`, `T-Store`, `T-*branch`, and
  `T-Sync-Execute` when its instruction is synchronous). -/
  | lane (t : Fin n) (rv : BitVec 64)
  /-- The lanes of `t`'s dynamic block have aligned on `t`'s synchronous instruction
  (`T-Sync-Arrive`). -/
  | arrive (t : Fin n)
  /-- The lanes of `t`'s dynamic block execute a memory, control or local instruction as one step,
  its effects serialized in the given order (`G-Collective-{Local,Mem,Cbranch}`). -/
  | collective (t : Fin n) (order : List (Fin n × BitVec 64))
  /-- The lanes of `t`'s dynamic block execute a subgroup instruction (`G-Collective-Subgroup`). -/
  | group (t : Fin n)
  deriving DecidableEq, Repr

/-- The step a choice names, if it is enabled. -/
def step {n : Nat} (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) :
    Choice n → Option (State n × List Emit)
  | .lane t rv =>
    let th := s.core.threads t
    if s.core.ub.isNone && th.running &&
        (pol.mode (classAt prog th.dyn.label th.pc)).laneOk (s.synced.contains (th.dyn, th.pc)) then
      let r := laneStep env prog t rv s.core
      some ({ s with core := r.1 }, r.2)
    else none
  | .arrive t =>
    let th := s.core.threads t
    if s.core.ub.isNone && th.running &&
        pol.mode (classAt prog th.dyn.label th.pc) == .synchronous &&
        s.core.aligned th.dyn th.pc && !s.synced.contains (th.dyn, th.pc) then
      some ({ s with synced := (th.dyn, th.pc) :: s.synced }, [])
    else none
  | .collective t order =>
    let th := s.core.threads t
    if s.core.ub.isNone && th.running && classAt prog th.dyn.label th.pc != .subgroup &&
        pol.mode (classAt prog th.dyn.label th.pc) == .collective &&
        s.core.aligned th.dyn th.pc &&
        isPermOf (order.map (·.1)) (lanes (s.core.atSite th.dyn th.pc)) then
      let r := runLanes env prog order s.core
      some ({ s with core := r.1 }, r.2)
    else none
  | .group t =>
    let th := s.core.threads t
    if s.core.ub.isNone && th.running && s.core.aligned th.dyn th.pc then
      match siteAt prog th.dyn.label th.pc with
      | some (.instr _ i) =>
        if i.cls = .subgroup then
          let r := groupStep env i (s.core.atSite th.dyn th.pc) s.core
          some ({ s with core := r.1 }, r.2)
        else none
      | _ => none
    else none

/-- `Exec pol env prog s tr s'`: the model `pol` admits an execution from `s` to `s'` that emits `tr`. -/
inductive Exec {n : Nat} (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) :
    List Emit → State n → Prop where
  | nil : Exec pol env prog s [] s
  | snoc {tr ev : List Emit} {s' s'' : State n} (c : Choice n) :
      Exec pol env prog s tr s' → step pol env prog s' c = some (s'', ev) →
      Exec pol env prog s (tr ++ ev) s''

/-- Every lane has returned. -/
def Core.done {n : Nat} (c : Core n) : Prop := ∀ t, (c.threads t).running = false

/-- No admitted execution reaches undefined behaviour. -/
def Safe {n : Nat} (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) : Prop :=
  ∀ tr s', Exec pol env prog s tr s' → s'.core.ub = none

/-- All lanes of `active` at the label of the entry block, with registers `regs`. -/
def init {n : Nat} (prog : Prog) (active : Fin n → Bool) (regs : Fin n → List (Id × Value))
    (mem : Mem) : State n :=
  { core := { threads := fun t => { running := active t, dyn := .entry prog.entry, regs := regs t },
              mem } }

end LeanSpv.Simt
