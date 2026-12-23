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
target of the current iteration, for switches the case constructs the lane may still fall through to). Branching to
a label on the stack pops to that frame. A loop header
reached through its back edge finds its own frame on top and keeps it, so lanes leaving in different
iterations meet in one dynamic merge block, while each iteration has its own continue instance.

**Modes.** A `SimtStepPolicy` assigns each instruction class a `Mode`. Subgroup instructions are
always collective. `CM`, `SM`, `SCF`, `SSO` are the direct models of Table 1.

**Choices and events.** `step` is a function of the state and a `Choice`: which lane or group moves,
the serialization order inside a collective step, and the value an atomic or plain load returns when
memory is `MemMode.free`. Each step emits the memory and barrier events it performs; `toGraph` numbers
them as `LeanSpv.Core.MemEvent`. Under `MemMode.sc` loads read the interleaved memory; under `.free`
they return the oracle's value, and the emitted graph is a candidate for an axiomatic model to judge.
A load or store of a composite is one step but one event per scalar, each at its own location.

**Calls.** `OpFunctionCall` suspends the caller in a `CallFrame` and enters the callee in the dynamic
block `Dyn.call`, which names the call site: lanes meet inside a function only if they called it from
the same instruction of the same dynamic block. Lanes that return, from whichever block, are again in
the caller's dynamic block, after the call. A program is one list of blocks, whose labels SPIR-V makes
unique in the module; `link` adds the functions a kernel calls.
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

/-- One index of an access chain: the register holding it, the distance between elements in bytes, the number
of elements when the type fixes it, and whether the index has a signed type. -/
structure PtrIndex where
  idx    : Id
  stride : Nat
  bound  : Option Nat := none
  signed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What a call needs to know of a function: its entry block and parameters. -/
structure Callee where
  entry  : Id
  params : List Id := []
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
  each index within its bound. The result points to a `ty`, by default to what `base` points to. -/
  | ptrChain (r base : Id) (offset : Nat) (indices : List PtrIndex) (ty : Option ElemTy := none)
  /-- `OpArrayLength` of the runtime array that starts `offset` bytes after `p`. -/
  | arrayLength (r p : Id) (offset stride : Nat)
  | bitFieldInsert (r base insert offset count : Id)
  | bitFieldExtract (r : Id) (signed : Bool) (base offset count : Id)
  | load (r p : Id) (acc : Access)
  | store (p v : Id) (acc : Access)
  | atomicRmw (r p : Id) (op : RmwOp) (v : Id) (acc : Access)
  /-- `eqAcc` holds if the exchange takes place, and `neqAcc`, whose semantics are the operand `Unequal`, if
  the instruction only reads. -/
  | atomicCompareExchange (r p v comparator : Id) (eqAcc : Access) (neqAcc : Access := {})
  /-- `OpLoad` and `OpStore` of a vector or structure whose scalars are at the given offsets from
  `p`. -/
  | loadComposite (r p : Id) (layout : MemLayout) (acc : Access)
  | storeComposite (p v : Id) (layout : MemLayout) (acc : Access)
  /-- `OpCopyMemory`, with the access attributes of the load and of the store. -/
  | copyMemory (dst src : Id) (layout : MemLayout) (loadAcc storeAcc : Access)
  | copyObject (r a : Id)
  /-- `OpBitcast` to a scalar (one entry) or vector with components `to`. -/
  | bitcast (r a : Id) (to : List ElemTy)
  | compositeInsert (r object composite : Id) (index : Nat)
  | vectorShuffle (r a b : Id) (components : List UInt32)
  | vectorExtractDynamic (r vector index : Id)
  | vectorInsertDynamic (r vector component index : Id)
  /-- `OpIAddCarry`, `OpISubBorrow`, `OpSMulExtended`. -/
  | wide (r : Id) (op : WideOp) (a b : Id)
  /-- `OpConvertUToPtr` to a `PhysicalStorageBuffer` pointer to `ty`. -/
  | convertUToPtr (r a : Id) (ty : ElemTy)
  /-- `OpConvertPtrToU` to an integer of type `ty`. -/
  | convertPtrToU (r p : Id) (ty : ElemTy)
  /-- `OpFunctionCall`; `r` is `none` when the result is `void` or not used. -/
  | call (r : Option Id) (callee : Callee) (args : List Id)
  | group (r : Id) (op : GroupInstr) (args : List Id)
  | controlBarrier (exec mem : Scope) (sem : MemSemMask)
  | memoryBarrier (scope : Scope) (sem : MemSemMask)
  deriving DecidableEq, Repr, Inhabited

/-- A function body, or several linked together. The first block is the entry block. -/
abbrev Prog := Fn Instr

/-- A function a kernel calls. -/
structure FnDef where
  params : List Id := []
  body   : Prog
  deriving DecidableEq, Repr, Inhabited

def FnDef.callee (f : FnDef) : Callee := ⟨f.body.entry, f.params⟩

/-- `main` together with the functions it may call. -/
def link (main : Prog) (fs : List FnDef) : Prog := ⟨main.blocks ++ fs.flatMap (·.body.blocks)⟩

/-! ## Instruction classes and policies -/

/-- The instruction classes Table 1 distinguishes. `control` is labels, terminators and calls. -/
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

/-- Every instruction is collective, those without effects on other lanes too. The strongest policy: what it admits,
every policy admits. -/
def Lockstep : SimtStepPolicy := { control := .collective, memory := .collective, local_ := .collective }
/-- Collective Memory: memory, subgroup operations, branches and labels are collective. -/
def CM : SimtStepPolicy := { control := .collective, memory := .collective }
/-- Synchronous Memory: memory is synchronous but not collective. -/
def SM : SimtStepPolicy := { control := .collective, memory := .synchronous }
/-- Synchronous Control Flow: lanes synchronize on entering and leaving basic blocks. -/
def SCF : SimtStepPolicy := { control := .collective, memory := .independent }
/-- Synchronous Subgroup Operations: only subgroup operations synchronize. -/
def SSO : SimtStepPolicy := { control := .independent, memory := .independent }

def Instr.cls : Instr → Class
  | .load .. | .store .. | .atomicRmw .. | .atomicCompareExchange .. | .memoryBarrier ..
  | .loadComposite .. | .storeComposite .. | .copyMemory .. => .memory
  | .call .. => .control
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
  /-- The entry block of a function called by instruction `pc` of `caller`. -/
  | call (caller : Dyn) (pc : Nat) (label : Id)
  deriving DecidableEq, Repr, Inhabited

def Dyn.label : Dyn → Id
  | .entry l | .step _ l | .merge _ l | .cont _ l | .call _ _ l => l

/-- An open construct of a lane. -/
structure Frame where
  header     : Dyn
  mergeLabel : Id
  /-- Continue target and header instance of the current iteration, until the lane reaches it. -/
  cont       : Option (Id × Dyn) := none
  /-- Case constructs of an `OpSwitch` that the lane may still enter, in order. -/
  cases      : List Id := []
  deriving DecidableEq, Repr, Inhabited

/-- The case constructs of an `OpSwitch`, in an order in which one falls through only to a later one. SPIR-V asks
this of the operands ("T1 must immediately precede T2 in the list of Target operands"), but leaves open where the
default construct belongs: it comes last, unless a literal selects it too. -/
def caseTargets : Term → List Id
  | .switch _ d cs => (cs.map (·.2) ++ [d]).eraseDups
  | _ => []

/-- The elements after the first `l`. -/
def after (l : Id) : List Id → List Id
  | [] => []
  | x :: xs => if x = l then xs else after l xs

/-- Open the construct a header block declares, whose case constructs are `cs`. A loop header whose own frame is on
top was reached through its back edge. -/
def openFrame (d : Dyn) (cs : List Id) : MergeAnn → List Frame → List Frame
  | .none, fs => fs
  | .selectionMerge m, fs => ⟨d, m, none, cs⟩ :: fs
  | .loopMerge m c, [] => [⟨d, m, some (c, d), []⟩]
  | .loopMerge m c, f :: fs =>
    if f.mergeLabel = m then { f with cont := some (c, d) } :: fs
    else ⟨d, m, some (c, d), []⟩ :: f :: fs

/-- The innermost open construct for which `l` is the merge block or the continue target. -/
def reconverge (l : Id) : List Frame → Option (Dyn × List Frame)
  | [] => none
  | f :: fs =>
    if f.mergeLabel = l then some (.merge f.header l, fs)
    else match f.cont with
      | some (c, it) => if c = l then some (.cont it l, { f with cont := none } :: fs)
        else reconverge l fs
      | none => reconverge l fs

/-- The dynamic block of a branch that leaves no construct. A case construct is a child of the switch, whether a lane
comes from there or falls through from another case (`SameSwitchHeader` in the TLA+ model). -/
def advance (d : Dyn) (l : Id) : List Frame → Dyn × List Frame
  | [] => (.step d l, [])
  | f :: fs => if l ∈ f.cases then (.step f.header l, ⟨f.header, f.mergeLabel, none, after l f.cases⟩ :: fs) else (.step d l, f :: fs)

/-- Destination of a branch to `l` out of a block instance `d` with merge annotation `m` and case constructs `cs`. -/
def branchTo (d : Dyn) (cs : List Id) (m : MergeAnn) (fs : List Frame) (l : Id) : Dyn × List Frame :=
  (reconverge l (openFrame d cs m fs)).getD (advance d l (openFrame d cs m fs))

/-- May a lane at `pc` of `e` with open constructs `fs` still enter the dynamic block (argument)
before it returns from the function it is in? This is membership in the paper's unknown set `U`. The
program counter matters for calls: a lane past a call does not make it again. -/
def mayReach (e : Dyn) (pc : Nat) (fs : List Frame) : Dyn → Bool
  | .entry _ => false
  | .step p l => e == p || mayReach e pc fs p || fs.any fun f => f.header == p && f.cases.contains l
  | .merge h l => e == h || mayReach e pc fs h || fs.any fun f => f.header == h && f.mergeLabel == l
  | .cont it l => e == it || mayReach e pc fs it || fs.any fun f => f.cont == some (l, it)
  | .call p k _ => (e == p && decide (pc ≤ k)) || mayReach e pc fs p

/-! ## Lane and machine states -/

/-- A suspended caller. -/
structure CallFrame where
  /-- Entry block of the function that was called. -/
  callee : Id
  dyn    : Dyn
  /-- Where to continue. -/
  pc     : Nat
  prev   : Id
  stack  : List Frame
  /-- Register for the result. -/
  ret    : Option Id
  /-- Number of the lane's variables at the call; the others belong to the callee. -/
  vars   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `σ_t`: program counter, dynamic block, registers, plus the lane's merge stack, the block it came
from (for `OpPhi`), its own variables, and its number of events so far. `pc = 0` is the label.

Registers are not saved across calls: result `<id>`s are unique in a module and functions are not
recursive, so a callee never overwrites a register its callers still use. -/
structure Thread where
  running : Bool := true
  /-- Was the invocation active when the shader started? -/
  launched : Bool := true
  dyn     : Dyn
  pc      : Nat := 0
  prev    : Id := 0
  stack   : List Frame := []
  regs    : List (Id × Value)
  priv    : Mem := []
  po      : Nat := 0
  /-- Callers, innermost first. -/
  calls   : List CallFrame := []
  /-- Number of variables whose function has returned. Their numbers are not used again, so that
  accesses through leftover pointers are out of bounds. -/
  retired : Nat := 0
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
  /-- Is a `Subgroup` control barrier undefined, like a wider one, unless all launched invocations of
  the subgroup execute it? If `false`, it synchronizes the lanes that reach it, which is all that
  SPIR-V asks for ("the scope restricted tangle"). -/
  fullSubgroupBarrier : Bool := true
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

/-- May the lane still enter dynamic block `d`, itself or after returning to a caller? -/
def mayReach (th : Thread) (d : Dyn) : Bool :=
  (th.calls.any fun c => c.dyn == d || Simt.mayReach c.dyn c.pc c.stack d) ||
    Simt.mayReach th.dyn th.pc th.stack d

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
  let t := branchTo th.dyn (caseTargets b.term) b.merge th.stack l
  { th with dyn := t.1, stack := t.2, pc := 0, prev := b.label }

/-- All `OpPhi`s of a block read their operands before any is bound. -/
def phis (th : Thread) : List Phi → Res (List (Id × Value))
  | [] => .ok []
  | p :: ps => do
    let src ← Res.ofOption .illTyped (p.incoming.find? (·.2 == th.prev))
    let v ← th.get src.1
    let vs ← th.phis ps
    .ok ((p.result, v) :: vs)

/-- Call a function. SPIR-V forbids recursion. -/
def enter (th : Thread) (r : Option Id) (f : Callee) (args : List Id) : Res Thread := do
  let vs ← th.getAll args
  if th.calls.any (·.callee == f.entry) || vs.length != f.params.length then .ub .illTyped
  else .ok { th with
    dyn := .call th.dyn th.pc f.entry, pc := 0, prev := th.dyn.label, stack := []
    regs := f.params.zip vs ++ th.regs
    calls := ⟨f.entry, th.dyn, th.pc + 1, th.prev, th.stack, r, th.priv.length⟩ :: th.calls }

/-- Return `v`. The variables of the function cease to exist. Returning from the entry point ends the
invocation. -/
def leave (th : Thread) (v : Option Value) : Res Thread := match th.calls with
  | [] => match v with
    | none => .ok { th with running := false }
    | some _ => .ub .illTyped
  | c :: cs =>
    let back : Thread := { th with
      dyn := c.dyn, pc := c.pc, prev := c.prev, stack := c.stack, calls := cs
      priv := th.priv.take c.vars, retired := th.retired + (th.priv.length - c.vars) }
    match c.ret, v with
    | some r, some v => .ok { back with regs := (r, v) :: th.regs }
    | none, _ => .ok back
    | some _, none => .ub .illTyped

end Thread

/-- Byte offset an access chain reaches from `off`. -/
def Thread.chain (th : Thread) : List PtrIndex → Nat → Res Nat
  | [], off => .ok off
  | x :: xs, off => do
    let i ← (← th.getS x.idx).asElement x.signed
    if x.bound.all (i < ·) then th.chain xs (off + x.stride * i) else .ub .outOfBoundsAccess

/-- An access performed by an instruction, before thread and position are attached. -/
abbrev Proto := EventKind × Access

/-- What a step loads under `MemMode.free`: a number whose bytes, least significant first, are those
of the value, however wide it is. -/
abbrev Oracle := Nat

/-- Load through `p`: the value, from the lane's own memory, shared memory or the oracle. Even free loads return the
contents of read-only memory. -/
def loadCell (mode : MemMode) (rv : Oracle) (th : Thread) (mem : Mem) (p : Ptr) :
    Res (BitVec 64) :=
  if p.isPrivate then th.priv.read p
  else match mode with
    | .sc => mem.read p
    | .free => do
      let b ← mem.resolve p
      if b.readOnly then mem.read p else .ok (p.ty.trunc (BitVec.ofNat 64 rv))

def readEvent (p : Ptr) (v : BitVec 64) (acc : Access) : List Proto :=
  if p.isPrivate then [] else [(.read p.loc p.ty.bytes ⟨v⟩ acc.atomic, acc)]

/-- Store `v` through `p`; returns the lane's memory and the shared memory. -/
def storeCell (th : Thread) (mem : Mem) (p : Ptr) (v : BitVec 64) : Res (Mem × Mem) :=
  if p.isPrivate then do .ok (← th.priv.write p v, mem)
  else do .ok (th.priv, ← mem.write p v)

def writeEvent (p : Ptr) (v : BitVec 64) (acc : Access) : List Proto :=
  if p.isPrivate then [] else [(.write p.loc p.ty.bytes ⟨v⟩ acc.atomic, acc)]

def rmwEvent (p : Ptr) (old new : BitVec 64) (acc : Access) : List Proto :=
  if p.isPrivate then [] else [(.rmw p.loc p.ty.bytes ⟨old⟩ ⟨new⟩, acc)]

/-- The scalar at `x.1` bytes from `p`. -/
def Ptr.member (p : Ptr) (x : Nat × ElemTy) : Ptr := { p with offset := p.offset + x.1, ty := x.2 }

/-- Load the scalars of a composite. -/
def loadAll (mode : MemMode) (rv : Oracle) (th : Thread) (mem : Mem) (p : Ptr) (acc : Access) :
    MemLayout → Res (List Scalar × List Proto)
  | [] => .ok ([], [])
  | x :: xs => do
    let v ← loadCell mode (rv >>> (8 * x.1)) th mem (p.member x)
    let r ← loadAll mode rv th mem p acc xs
    .ok (.ofCell x.2 v :: r.1, readEvent (p.member x) v acc ++ r.2)

/-- Store the scalars of a composite; returns the lane's memory and the shared memory. -/
def storeAll (p : Ptr) (acc : Access) : MemLayout → List Scalar → Thread → Mem →
    Res (Mem × Mem × List Proto)
  | [], [], th, mem => .ok (th.priv, mem, [])
  | x :: xs, s :: ss, th, mem => do
    let v ← s.toCell x.2
    let ms ← storeCell th mem (p.member x) v
    let r ← storeAll p acc xs ss { th with priv := ms.1 } ms.2
    .ok (r.1, r.2.1, writeEvent (p.member x) v acc ++ r.2.2)
  | _, _, _, _ => .ub .illTyped

def Value.asComp : Value → Res (List Scalar)
  | .comp xs => .ok xs
  | .scalar .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- Execute one non-group instruction for one lane. -/
def execInstr (mode : MemMode) (rv : Oracle) (th : Thread) (mem : Mem) :
    Instr → Res (Thread × Mem × List Proto)
  | .undef r => .ok (th.def_ r (.scalar .poison), mem, [])
  | .variable r sc ty count =>
    if sc = .function ∨ sc = .private_ then
      let b := th.priv.length + th.retired
      let buf : Buffer := .ofWords sc b ty (List.replicate count none)
      .ok ({ th with priv := th.priv ++ [buf] }.def_ r
        (.scalar (.ptr ⟨sc, b, 0, ty⟩)), mem, [])
    else .ub .illTyped
  | .bin r op a b => do .ok (th.def_ r (← Value.bin op (← th.get a) (← th.get b)), mem, [])
  | .un r op a => do .ok (th.def_ r (← Value.un op (← th.get a)), mem, [])
  | .select r c a b => do
    let c ← (← th.getS c).asBool
    .ok (th.def_ r (← th.get (if c then a else b)), mem, [])
  | .uMulExtended r a b => do
    .ok (th.def_ r (← evalUMulExtended (← th.getS a) (← th.getS b)), mem, [])
  | .compositeConstruct r xs => do
    .ok (th.def_ r (.comp (← mapScalars (← th.getAll xs))), mem, [])
  | .compositeExtract r a i => do
    let .comp xs ← th.get a | .ub .illTyped
    .ok (th.def_ r (.scalar (← Res.ofOption .illTyped xs[i]?)), mem, [])
  | .accessChain r base index => do
    let p ← (← th.getS base).asPtr
    let i ← (← th.getS index).asU32
    .ok (th.def_ r (.scalar (.ptr { p with offset := p.offset + p.ty.bytes * i.toNat })), mem, [])
  | .ptrChain r base offset indices ty => do
    let p ← (← th.getS base).asPtr
    let off ← th.chain indices (p.offset + offset)
    .ok (th.def_ r (.scalar (.ptr { p with offset := off, ty := ty.getD p.ty })), mem, [])
  | .arrayLength r p offset stride => do
    let p ← (← th.getS p).asPtr
    let b ← Res.ofOption .outOfBoundsAccess (mem.at? p)
    let n := (b.bytes.length - (p.offset + offset)) / stride
    .ok (th.def_ r (.scalar (.u32 (BitVec.ofNat 32 n))), mem, [])
  | .bitFieldInsert r base ins offset count => do
    let v ← evalBitFieldInsert (← th.getS base) (← th.getS ins) (← th.getS offset) (← th.getS count)
    .ok (th.def_ r (.scalar v), mem, [])
  | .bitFieldExtract r signed base offset count => do
    let v ← evalBitFieldExtract signed (← th.getS base) (← th.getS offset) (← th.getS count)
    .ok (th.def_ r (.scalar v), mem, [])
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
    let new := (op.eval (old.setWidth p.ty.bits) (v.setWidth p.ty.bits)).setWidth 64
    let ms ← storeCell th mem p new
    .ok ({ th with priv := ms.1 }.def_ r (.scalar (.ofCell p.ty old)), ms.2,
      rmwEvent p old new acc)
  | .atomicCompareExchange r p v cmp eqAcc neqAcc => do
    let p ← (← th.getS p).asPtr
    let v ← (← th.getS v).toCell p.ty
    let cmp ← (← th.getS cmp).toCell p.ty
    let old ← loadCell mode rv th mem p
    if old = cmp then
      let ms ← storeCell th mem p v
      .ok ({ th with priv := ms.1 }.def_ r (.scalar (.ofCell p.ty old)), ms.2,
        rmwEvent p old v eqAcc)
    else .ok (th.def_ r (.scalar (.ofCell p.ty old)), mem, readEvent p old neqAcc)
  | .memoryBarrier scope sem =>
    .ok ({ th with pc := th.pc + 1 }, mem, [(.memoryBarrier, { scope, sem })])
  | .loadComposite r p layout acc => do
    let p ← (← th.getS p).asPtr
    let vs ← loadAll mode rv th mem p acc layout
    .ok (th.def_ r (.comp vs.1), mem, vs.2)
  | .storeComposite p v layout acc => do
    let p ← (← th.getS p).asPtr
    let xs ← (← th.get v).asComp
    let r ← storeAll p acc layout xs th mem
    .ok ({ th with priv := r.1, pc := th.pc + 1 }, r.2.1, r.2.2)
  | .copyMemory dst src layout la sa => do
    let q ← (← th.getS dst).asPtr
    let p ← (← th.getS src).asPtr
    let vs ← loadAll mode rv th mem p la layout
    let r ← storeAll q sa layout vs.1 th mem
    .ok ({ th with priv := r.1, pc := th.pc + 1 }, r.2.1, vs.2 ++ r.2.2)
  | .copyObject r a => do .ok (th.def_ r (← th.get a), mem, [])
  | .bitcast r a to => do .ok (th.def_ r (← (← th.get a).bitcast to), mem, [])
  | .compositeInsert r x a i => do
    let xs ← (← th.get a).asComp
    let x ← th.getS x
    .ok (th.def_ r (← insertAt .illTyped xs i x), mem, [])
  | .vectorShuffle r a b ks => do
    let xs ← (← th.get a).asComp
    let ys ← (← th.get b).asComp
    .ok (th.def_ r (.comp (← shuffleOf (xs ++ ys) ks)), mem, [])
  | .vectorExtractDynamic r a i => do
    let xs ← (← th.get a).asComp
    let i ← (← th.getS i).asIndex
    -- "Behavior is undefined if Index's value is … greater than or equal to the number of components"
    .ok (th.def_ r (.scalar (← Res.ofOption .outOfBoundsAccess xs[i]?)), mem, [])
  | .vectorInsertDynamic r a x i => do
    let xs ← (← th.get a).asComp
    let x ← th.getS x
    let i ← (← th.getS i).asIndex
    .ok (th.def_ r (← insertAt .outOfBoundsAccess xs i x), mem, [])
  | .wide r op a b => do .ok (th.def_ r (← Value.wide op (← th.get a) (← th.get b)), mem, [])
  | .convertUToPtr r a ty => do
    let a ← (← th.getS a).asIndex
    .ok (th.def_ r (.scalar (.ptr (.ofAddress ty (BitVec.ofNat 64 a)))), mem, [])
  | .convertPtrToU r p ty => do
    let p ← (← th.getS p).asPtr
    if p.sc = .physicalStorageBuffer then .ok (th.def_ r (.scalar (.ofCell ty p.address)), mem, [])
    else .ub .illTyped
  | .call r f args => do .ok (← th.enter r f args, mem, [])
  | .group .. | .controlBarrier .. => .ub .illTyped
where
  mapScalars : List Value → Res (List Scalar)
    | [] => .ok []
    | v :: vs => do
      let s ← v.asScalar
      let ss ← mapScalars vs
      .ok (s :: ss)

/-- Does a selector take the case with this literal? "If the type is narrower than 32 bits, high-order
bits" of the literal are its sign or zero extension, so only the low-order ones are compared. -/
def Scalar.takes : Scalar → Res (UInt64 → Bool)
  | .u8 v => .ok fun k => k.toBitVec.setWidth 8 == v
  | .u16 v => .ok fun k => k.toBitVec.setWidth 16 == v
  | .u32 v => .ok fun k => k.toBitVec == v.setWidth 64
  | .u64 v => .ok fun k => k.toBitVec == v
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- Execute the terminator of `b`. -/
def execTerm (th : Thread) (b : Block Instr) : Res Thread := match b.term with
  | .branch l => .ok (th.goto b l)
  | .branchCond c t f => do
    let c ← (← th.getS c).asBool
    .ok (th.goto b (if c then t else f))
  | .switch s d cs => do
    let v ← (← th.getS s).takes
    .ok (th.goto b (match cs.find? (v ·.1) with | some c => c.2 | none => d))
  | .return_ => th.leave none
  | .returnVal v => do th.leave (some (← th.get v))
  | .unreachable => .ub .unreachable

/-- Execute the site one lane is at. -/
def laneExec (prog : Prog) (mode : MemMode) (rv : Oracle) (th : Thread) (mem : Mem) :
    Res (Thread × Mem × List Proto) := match siteAt prog th.dyn.label th.pc with
  | some (.label b) => do
    let vs ← th.phis b.phis
    .ok ({ th with regs := vs ++ th.regs, pc := th.pc + 1 }, mem, [])
  | some (.instr _ i) => execInstr mode rv th mem i
  | some (.term b) => do .ok (← execTerm th b, mem, [])
  | none => .ub .illTyped

/-! ## Steps -/

section
variable {n : Nat}

def setLane (f : Fin n → Thread) (t : Fin n) (th : Thread) : Fin n → Thread :=
  fun u => if u = t then th else f u

/-- Attach thread and position to the events of one instruction. -/
def emits (env : Env) (t : Fin n) (po : Nat) (evs : List Proto) : List Emit :=
  evs.zipIdx.map fun (e, k) =>
    { thread := env.tid t, poIndex := po + k, kind := e.1, memScope := e.2.scope, memSem := e.2.sem,
      isPriv := e.2.isPriv }

theorem emits_mem {env : Env} {t : Fin n} {po : Nat} {evs : List Proto} {e : Emit}
    (h : e ∈ emits env t po evs) : e.thread = env.tid t ∧ ∃ a, (e.kind, a) ∈ evs := by
  simp only [emits, List.mem_map] at h
  obtain ⟨⟨⟨kind, acc⟩, i⟩, hx, rfl⟩ := h
  exact ⟨rfl, acc, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)⟩

/-- One lane executes its instruction. -/
def laneStep (env : Env) (prog : Prog) (t : Fin n) (rv : Oracle) (c : Core n) :
    Core n × List Emit :=
  match laneExec prog env.memMode rv (c.threads t) c.mem with
  | .ub r => ({ c with ub := some r }, [])
  | .ok (th, mem, evs) =>
    ({ c with threads := setLane c.threads t { th with po := th.po + evs.length }, mem },
      emits env t (c.threads t).po evs)

/-- The lanes execute one after another, without anything in between. -/
def runLanes (env : Env) (prog : Prog) :
    List (Fin n × Oracle) → Core n → Core n × List Emit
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
      else !(c.threads u).mayReach d

/-- The first undefined behaviour among the lanes in `ls`. -/
def firstUb {α : Type} (f : Fin n → Res α) (ls : List (Fin n)) : Option UbReason :=
  ls.findSome? fun u => (f u).ub?

def Res.getD {α : Type} (d : α) : Res α → α
  | .ok a => a
  | .ub _ => d

/-- Must every launched invocation of the subgroup execute a control barrier of this scope? "When
Execution is Workgroup or larger, behavior is undefined unless all invocations within Execution execute
the same dynamic instance of this instruction." An invocation that has returned does not. -/
def Env.needsAll (env : Env) : Scope → Bool
  | .invocation => false
  | .subgroup => env.fullSubgroupBarrier
  | _ => true

/-- Is some launched invocation missing from `act`? -/
def Core.missing (c : Core n) (act : Fin n → Bool) : Bool :=
  (List.finRange n).any fun u => (c.threads u).launched && !act u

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
    if env.needsAll exec && c.missing act then ({ c with ub := some .divergentBarrier }, [])
    else ({ c with threads, barriers := c.barriers + 1 },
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
  | lane (t : Fin n) (rv : Oracle)
  /-- The lanes of `t`'s dynamic block have aligned on `t`'s synchronous instruction
  (`T-Sync-Arrive`). -/
  | arrive (t : Fin n)
  /-- The lanes of `t`'s dynamic block execute a memory, control or local instruction as one step,
  its effects serialized in the given order (`G-Collective-{Local,Mem,Cbranch}`). -/
  | collective (t : Fin n) (order : List (Fin n × Oracle))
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
  { core := { threads := fun t => { running := active t, launched := active t,
                                    dyn := .entry prog.entry, regs := regs t },
              mem } }

end LeanSpv.Simt
