import LeanSpv.Lift.TypeCheck
import LeanSpv.Simt.SimtStep

/-!
# From validated modules to `Simt` programs (`LeanSpv.Lift.LiftModule`)

`lift` turns a compute entry point into a `LiftedKernel`: a `Simt.Prog`, the registers to preload
(constants and built-ins), and the layout of the memory it expects.

* **Registers** hold a value as the list of its leaves (`Ty.leafOffsets`), so composites are flat.
* **Memory** is bytes. Pointers to a variable whose leaves are all 64-bit are pointers to 64-bit integers,
  other pointers are to 32-bit ones, and accesses to 64-bit members of descriptors convert them. A
  variable without explicit layout is packed, so there a 64-bit integer among 32-bit ones is accessed in
  halves, low half first. Booleans, which only such variables can hold, are 0 or 1.
* **Calls** are inlined. The call becomes a construct whose merge block is the return point, so that
  lanes returning from different places meet there, as they do on return from a SPIR-V function.
* **Built-in inputs** are initialized `Private` variables.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Cfg LeanSpv.Simt

/-! ## The result -/

/-- A buffer the kernel expects. `Ptr.binding` of its pointers is `index`. -/
structure BufferDesc where
  sc      : StorageClass
  set     : Nat
  binding : Nat
  index   : Nat
  cell    : ElemTy
  ty      : Ty
  readOnly : Bool
  deriving Repr, Inhabited

/-- A register to preload with a component of a built-in. -/
structure BuiltInReg where
  reg  : Id
  var  : BuiltInVar
  comp : Nat
  deriving Repr, Inhabited

structure LiftedKernel where
  name      : String
  localSize : Nat × Nat × Nat
  prog      : Prog
  consts    : List (Id × Value)
  builtIns  : List BuiltInReg
  buffers   : List BufferDesc
  /-- The module declares the Vulkan memory model. -/
  vulkanMemory : Bool
  deriving Repr, Inhabited

/-! ## Lifting state -/

/-- What the lifter knows about a pointer-valued register. -/
structure PtrInfo where
  sc       : StorageClass
  ty       : Ty
  cell     : ElemTy
  coherent : Bool := false
  deriving Repr, Inhabited

structure OpenBlock where
  label : Id
  phis  : List Phi := []
  body  : Array Instr := #[]
  deriving Inhabited

structure LState where
  next   : Id
  typeOf : IdMap Ty := {}
  ptrs   : IdMap PtrInfo := {}
  cur    : OpenBlock
  blocks : Array (Block Instr) := #[]
  /-- Registers of the constants the lifter itself needs. -/
  extra  : Array (Id × Value) := #[]
  deriving Inhabited

abbrev L := StateT LState M

def fail {α : Type} (e : LiftError) : L α := throw e
def fresh : L Id := modifyGet fun s => (s.next, { s with next := s.next + 1 })
def emit (i : Instr) : L Unit := modify fun s => { s with cur.body := s.cur.body.push i }
def setType (r : Id) (t : Ty) : L Unit := modify fun s => { s with typeOf := s.typeOf.insert r t }
def setPtr (r : Id) (p : PtrInfo) : L Unit := modify fun s =>
  { s with ptrs := s.ptrs.insert r p, typeOf := s.typeOf.insert r (.ptr p.sc p.ty) }
def typeOf (r : Id) : L Ty := do liftM (need s!"type of register {r}" (← get).typeOf[r]?)
def ptrOf (r : Id) : L PtrInfo := do
  match (← get).ptrs[r]? with
  | some p => return p
  | none => fail (.unsupported s!"register {r} is not a pointer into a known variable")

/-- A register holding `v` from the start. -/
def constReg (v : Value) : L Id := do
  match (← get).extra.toList.find? (·.2 == v) with
  | some (r, _) => return r
  | none =>
    let r ← fresh
    modify fun s => { s with extra := s.extra.push (r, v) }
    return r

def u32Reg (n : Nat) : L Id := constReg (.scalar (.u32 (BitVec.ofNat 32 n)))
def trueReg : L Id := constReg (.scalar (.bool true))

/-- Emit an instruction with a new result. -/
def emitR (f : Id → Instr) : L Id := do
  let r ← fresh
  emit (f r)
  return r

/-- `r := a`. -/
def copy (r a : Id) : L Unit := do
  emit (.select r (← trueReg) a a)
  if let some p := (← get).ptrs[a]? then setPtr r p

/-! ## Composites -/

/-- Registers holding the leaves `k ..< k + n` of `a`, whose type is `t`. -/
def leavesOf (a : Id) (t : Ty) (k n : Nat) : L (List Id) := do
  if t.scalar?.isSome then return [a]
  (List.range n).mapM fun j => emitR fun r => .compositeExtract r a (k + j)

def allLeavesOf (a : Id) : L (List Id) := do
  let t ← typeOf a
  leavesOf a t 0 t.arity

/-- Bind `r : t` to the value with leaves `xs`. -/
def build (r : Id) (t : Ty) (xs : List Id) : L Unit := do
  match t.scalar?, xs with
  | some _, [x] => copy r x
  | _, _ => emit (.compositeConstruct r xs)

/-! ## Memory -/

/-- The cell type of a variable: 64-bit when nothing in it is smaller. -/
def cellOf (t : Ty) : ElemTy := if t.allLeaves (· == .i64) then .u64 else .u32

/-- Pointer to the byte `off` after `p`. -/
def ptrAt (p : Id) (off : Nat) : L Id :=
  if off = 0 then return p else emitR fun r => .ptrChain r p off []

/-- Is a 64-bit integer behind the pointer accessed as one? The packed layout of variables without an
explicit one may misalign it unless everything in the variable is 64-bit. -/
def PtrInfo.whole64 (info : PtrInfo) : Bool :=
  info.cell == .u64 || !(info.sc == .function || info.sc == .private_ || info.sc == .workgroup)

/-- Pointer to the 64-bit integer `off` bytes after `p`. -/
def ptrAt64 (p : Id) (info : PtrInfo) (off : Nat) : L Id :=
  if info.cell = .u64 then ptrAt p off else emitR fun r => .ptrChain r p off [] (some .u64)

def loadLeaf (p : Id) (info : PtrInfo) (acc : Access) (off : Nat) : Leaf → L Id
  | .i32 => do
    let q ← ptrAt p off
    emitR (.load · q acc)
  | .bool => do
    let q ← ptrAt p off
    let x ← emitR (.load · q acc)
    let z ← u32Reg 0
    emitR (.bin · .iNotEqual x z)
  | .i64 => do
    if info.whole64 then
      let q ← ptrAt64 p info off
      emitR (.load · q acc)
    else
      let q ← ptrAt p off
      let hi ← ptrAt p (off + 4)
      let a ← emitR (.load · q acc)
      let b ← emitR (.load · hi acc)
      join64 a b
where
  join64 (lo hi : Id) : L Id := do
    let a ← emitR (.un · (.uConvert .u64) lo)
    let b ← emitR (.un · (.uConvert .u64) hi)
    let s ← u32Reg 32
    let c ← emitR (.bin · .shiftLeftLogical b s)
    emitR (.bin · .bitwiseOr a c)

/-- The halves of a 64-bit register. -/
def split64 (x : Id) : L (Id × Id) := do
  let lo ← emitR (.un · (.uConvert .u32) x)
  let s ← u32Reg 32
  let t ← emitR (.bin · .shiftRightLogical x s)
  return (lo, ← emitR (.un · (.uConvert .u32) t))

def storeLeaf (p : Id) (info : PtrInfo) (acc : Access) (off : Nat) (x : Id) : Leaf → L Unit
  | .i32 => do emit (.store (← ptrAt p off) x acc)
  | .bool => do
    let one ← u32Reg 1
    let zero ← u32Reg 0
    let c ← emitR (.select · x one zero)
    emit (.store (← ptrAt p off) c acc)
  | .i64 => do
    if info.whole64 then emit (.store (← ptrAt64 p info off) x acc)
    else
      let (lo, hi) ← split64 x
      emit (.store (← ptrAt p off) lo acc)
      emit (.store (← ptrAt p (off + 4)) hi acc)

def layoutOf (t : Ty) : L (List (Nat × Leaf)) := do
  match t.leafOffsets 0 with
  | some ls => return ls
  | none => fail (.unsupported s!"values of type {t} in memory")

/-- `r := *p`. -/
def loadTo (r p : Id) (acc : Access) : L Unit := do
  let info ← ptrOf p
  match ← layoutOf info.ty, info.ty.scalar?, info.cell with
  | _, some .i32, _ | _, some .i64, .u64 => emit (.load r p acc)
  | ls, _, _ => build r info.ty (← ls.mapM fun (off, l) => loadLeaf p info acc off l)

/-- `*p := x`. -/
def storeFrom (p x : Id) (acc : Access) : L Unit := do
  let info ← ptrOf p
  let ls ← layoutOf info.ty
  let xs ← leavesOf x info.ty 0 ls.length
  for ((off, l), y) in ls.zip xs do storeLeaf p info acc off y l

/-- Number of cells of a variable of known size. -/
def cellCount (t : Ty) (cell : ElemTy) : Nat := (t.size + cell.bytes - 1) / cell.bytes

/-- `OpVariable` in invocation-private storage. -/
def declare (r : Id) (sc : StorageClass) (t : Ty) : L Unit := do
  let cell := cellOf t
  emit (.variable r sc cell (cellCount t cell))
  setPtr r { sc, ty := t, cell }

/-! ## Instructions -/

structure Ctx where
  table  : ModuleTable
  view   : ModuleView
  vulkan : Bool

/-- The renaming of a function instance: results, labels and parameters. -/
abbrev Frame := IdMap Id

def look (fr : Frame) (x : Id) : Id := fr.getD x x

/-- Attributes of a plain load or store. Under the Vulkan memory model the memory operands say it all.
Otherwise accesses are non-private, `Coherent` ones are made available and visible at queue-family
scope, and `Workgroup` ones at workgroup scope. -/
def accessOf (cx : Ctx) (info : PtrInfo) (write : Bool) (ops : List UInt32) : L Access := do
  let flag := if write then MemSemMask.makeAvailable else MemSemMask.makeVisible
  if info.sc = .function ∨ info.sc = .private_ then return {}
  if cx.vulkan then
    let mask := ops.headD 0
    -- the operands of the bits, lowest first: an alignment, then the scopes of availability and of visibility
    let rest := ops.drop (1 + (if mask &&& 2 != 0 then 1 else 0) + if !write && mask &&& 8 != 0 then 1 else 0)
    let bit : UInt32 := if write then 8 else 0x10
    let isPriv := mask &&& 0x20 == 0
    if mask &&& bit = 0 then return { isPriv }
    let scope ← liftM (cx.table.scope (rest.headD 0))
    return { scope, sem := flag, isPriv }
  match info.sc with
  | .workgroup => return { scope := .workgroup, sem := flag }
  | _ => return if info.coherent then { scope := .queueFamily, sem := flag } else {}

def atomicAccess (cx : Ctx) (scope sem : Id) : L Access := do
  return { atomic := true, scope := ← liftM (cx.table.scope scope), sem := ← liftM (cx.table.sem sem) }

/-- A pointer through which the integer behind `p` is accessed as a whole. -/
def atomicPtr (p : Id) : L Id := do
  let info ← ptrOf p
  match info.ty.scalar? with
  | some .i32 => return p
  | some .i64 => if info.whole64 then ptrAt64 p info 0 else
      fail (.unsupported "atomic access to a 64-bit integer that may be misaligned")
  | _ => fail (.unsupported s!"atomic access to {info.ty}")

/-- `OpAccessChain`: walk the pointee type, adding constant offsets and collecting dynamic indices. An index of a
signed type is signed, so a constant whose sign bit is set is negative: it is left to the run, which finds it out of
bounds. -/
def chainOf (cx : Ctx) (fr : Frame) : Ty → List Id → Nat → List PtrIndex → L (Ty × Nat × List PtrIndex)
  | t, [], off, dyn => return (t, off, dyn.reverse)
  | t, i :: is, off, dyn => do
    let signed := (← typeOf (look fr i)) matches .int _ true
    let negative := signed && match cx.table.consts[i]? with | some (.scalar s) => s.msb | _ => false
    match if negative then none else cx.table.constNat? i with
    | some k => match t.member? k with
      | some (e, o, _) => chainOf cx fr e is (off + o) dyn
      | none => fail (.malformed s!"index {k} into {t}")
    | none => match t.element? with
      | some (e, stride, bound) => chainOf cx fr e is off (⟨look fr i, stride, bound, signed⟩ :: dyn)
      | none => fail (.malformed s!"dynamic index into {t}")

def rmwOp? : Opcode → Option RmwOp
  | .OpAtomicIAdd => some .iAdd | .OpAtomicISub => some .iSub | .OpAtomicExchange => some .exchange
  | .OpAtomicUMin => some .uMin | .OpAtomicUMax => some .uMax
  | .OpAtomicAnd => some .and | .OpAtomicOr => some .or | .OpAtomicXor => some .xor
  | _ => none

def reduceOp? : Opcode → Option ReduceOp
  | .OpGroupNonUniformIAdd => some .iAdd | .OpGroupNonUniformIMul => some .iMul
  | .OpGroupNonUniformUMin => some .uMin | .OpGroupNonUniformUMax => some .uMax
  | .OpGroupNonUniformBitwiseAnd => some .bitwiseAnd | .OpGroupNonUniformBitwiseOr => some .bitwiseOr
  | .OpGroupNonUniformBitwiseXor => some .bitwiseXor
  | _ => none

/-- Subgroup instructions whose operands after the scope are all values. -/
def groupOp? : Opcode → Option GroupInstr
  | .OpGroupNonUniformElect => some .elect
  | .OpGroupNonUniformAll => some .all
  | .OpGroupNonUniformAny => some .any
  | .OpGroupNonUniformAllEqual => some .allEqual
  | .OpGroupNonUniformBallot => some .ballot
  | .OpGroupNonUniformBallotFindLSB => some .ballotFindLSB
  | .OpGroupNonUniformBallotFindMSB => some .ballotFindMSB
  | .OpGroupNonUniformBroadcastFirst => some .broadcastFirst
  | .OpGroupNonUniformBroadcast => some .broadcast
  | .OpGroupNonUniformShuffle => some .shuffle
  | .OpGroupNonUniformShuffleXor => some .shuffleXor
  | .OpGroupNonUniformShuffleUp => some .shuffleUp
  | .OpGroupNonUniformShuffleDown => some .shuffleDown
  | _ => none

def groupOperation (w : UInt32) : L GroupOp := match w with
  | 0 => return .reduce
  | 1 => return .inclusiveScan
  | 2 => return .exclusiveScan
  | 3 => return .clusteredReduce
  | w => fail (.unsupported s!"group operation {w}")

def glslBin? : GlslStd450Op → Option BinOp
  | .UMin => some .uMin | .UMax => some .uMax | .SMin => some .sMin | .SMax => some .sMax
  | _ => none

def glslUn? : GlslStd450Op → Option UnOp
  | .FindILsb => some .findILsb | .FindUMsb => some .findUMsb | .FindSMsb => some .findSMsb
  | _ => none

/-- `r : t := f a b` with a carry or borrow: `less` compares to give the second member. -/
def withCarry (r : Id) (op : BinOp) (a b : Id) (wide : Bool) : L Unit := do
  let x ← emitR (.bin · op a b)
  let c ← match op with
    | .iAdd => emitR (.bin · .uLessThan x a)
    | _ => emitR (.bin · .uLessThan a b)
  let one ← if wide then constReg (.scalar (.u64 1)) else u32Reg 1
  let zero ← if wide then constReg (.scalar (.u64 0)) else u32Reg 0
  let y ← emitR (.select · c one zero)
  emit (.compositeConstruct r [x, y])

/-- Require execution scope `Subgroup`. -/
def subgroupScope (cx : Ctx) (s : Id) : L Unit := do
  if (← liftM (cx.table.scope s)) ≠ .subgroup then
    fail (.unsupported "group instruction at a scope other than Subgroup")

/-- Lift one instruction other than calls, `OpPhi` and merges. `ws` are its operand words. -/
def liftInst (cx : Ctx) (fr : Frame) (i : Inst) : L Unit := do
  let x (w : UInt32) : Id := look fr w
  let ws := i.raw.operands.toList
  let r := x (i.resultId?.getD 0)
  let ty ← match i.resultType? with
    | some t => liftM (cx.table.ty t)
    | none => pure .void
  if i.resultId?.isSome then setType r ty
  match i.op, ws with
  | .OpNop, _ | .OpLine, _ | .OpNoLine, _ => return
  | .OpUndef, _ =>
    if ty.scalar?.isSome then emit (.undef r) else
      let u ← emitR .undef
      emit (.compositeConstruct r (List.replicate ty.arity u))
  | .OpVariable, _ :: _ :: _ :: init =>
    match ty with
    | .ptr _ t =>
      declare r .function t
      if let v :: _ := init then storeFrom r (x v) {}
    | t => fail (.malformed s!"variable of type {t}")
  | .OpLoad, _ :: _ :: p :: ops =>
    let acc ← accessOf cx (← ptrOf (x p)) false ops
    loadTo r (x p) acc
  | .OpStore, p :: v :: ops =>
    let acc ← accessOf cx (← ptrOf (x p)) true ops
    storeFrom (x p) (x v) acc
  | .OpCopyMemory, dst :: src :: ops =>
    let (target, source) := splitMemoryOperands ops
    let t ← fresh
    setType t (← ptrOf (x src)).ty
    loadTo t (x src) (← accessOf cx (← ptrOf (x src)) false (if source.isEmpty then target else source))
    storeFrom (x dst) t (← accessOf cx (← ptrOf (x dst)) true target)
  | .OpAccessChain, _ :: _ :: p :: is | .OpInBoundsAccessChain, _ :: _ :: p :: is =>
    let info ← ptrOf (x p)
    let (t, off, dyn) ← chainOf cx fr info.ty is 0 []
    emit (.ptrChain r (x p) off dyn)
    setPtr r { info with ty := t }
  | .OpArrayLength, [_, _, p, m] =>
    let info ← ptrOf (x p)
    match info.ty.member? m.toNat with
    | some (.runtimeArray _ stride, off, _) => emit (.arrayLength r (x p) off stride)
    | _ => fail (.malformed "OpArrayLength of something other than a runtime array")
  | .OpCopyObject, [_, _, a] | .OpCopyLogical, [_, _, a] => copy r (x a)
  | .OpBitcast, [_, _, a] =>
    let from_ ← typeOf (x a)
    if from_.shape = ty.shape ∧ ty.shape.isSome then copy r (x a) else
    match from_.shape, ty.shape with
    | some [.i64], some [.i32, .i32] =>
      let (lo, hi) ← split64 (x a)
      emit (.compositeConstruct r [lo, hi])
    | some [.i32, .i32], some [.i64] =>
      let ls ← allLeavesOf (x a)
      copy r (← loadLeaf.join64 (ls.headD 0) (ls.getD 1 0))
    | _, _ => fail (.unsupported s!"bitcast from {from_} to {ty}")
  | .OpSelect, [_, _, c, a, b] =>
    let ct ← typeOf (x c)
    if ct = .bool then
      if (← get).ptrs.contains (x a) then fail (.unsupported "selection between pointers")
      emit (.select r (x c) (x a) (x b))
    else
      let cs ← allLeavesOf (x c)
      let as ← allLeavesOf (x a)
      let bs ← allLeavesOf (x b)
      build r ty (← ((cs.zip (as.zip bs)).mapM fun (c, a, b) => emitR (.select · c a b)))
  | .OpUMulExtended, [_, _, a, b] => emit (.uMulExtended r (x a) (x b))
  | .OpIAddCarry, [_, _, a, b] => withCarry r .iAdd (x a) (x b) ((← typeOf (x a)).scalar? = some .i64)
  | .OpISubBorrow, [_, _, a, b] => withCarry r .iSub (x a) (x b) ((← typeOf (x a)).scalar? = some .i64)
  | .OpAny, [_, _, a] => fold r (← allLeavesOf (x a)) .logicalOr
  | .OpAll, [_, _, a] => fold r (← allLeavesOf (x a)) .logicalAnd
  | .OpBitFieldInsert, [_, _, a, b, o, n] =>
    scalarOnly ty
    emit (.bitFieldInsert r (x a) (x b) (x o) (x n))
  | .OpBitFieldUExtract, [_, _, a, o, n] =>
    scalarOnly ty
    emit (.bitFieldExtract r false (x a) (x o) (x n))
  | .OpBitFieldSExtract, [_, _, a, o, n] =>
    scalarOnly ty
    emit (.bitFieldExtract r true (x a) (x o) (x n))
  | .OpCompositeConstruct, _ :: _ :: as => build r ty (← as.mapM fun a => allLeavesOf (x a)).flatten
  | .OpCompositeExtract, _ :: _ :: a :: is =>
    let t ← typeOf (x a)
    match t.walk (is.map (·.toNat)) with
    | some (e, _, k) =>
      if e.scalar?.isSome then emit (.compositeExtract r (x a) k)
      else build r e (← leavesOf (x a) t k e.arity)
    | none => fail (.malformed s!"component outside {t}")
  | .OpCompositeInsert, _ :: _ :: o :: a :: is =>
    match ty.walk (is.map (·.toNat)) with
    | some (e, _, k) =>
      let as ← allLeavesOf (x a)
      build r ty (as.take k ++ (← allLeavesOf (x o)) ++ as.drop (k + e.arity))
    | none => fail (.malformed s!"component outside {ty}")
  | .OpVectorShuffle, _ :: _ :: a :: b :: ks =>
    let all := (← allLeavesOf (x a)) ++ (← allLeavesOf (x b))
    build r ty (← ks.mapM fun k => match all[k.toNat]? with
      | some y => return y
      | none => emitR .undef)
  | .OpAtomicLoad, [_, _, p, s, m] =>
    let q ← atomicPtr (x p)
    emit (.load r q (← atomicAccess cx s m))
  | .OpAtomicStore, [p, s, m, v] =>
    let q ← atomicPtr (x p)
    emit (.store q (x v) (← atomicAccess cx s m))
  | .OpAtomicIIncrement, [_, _, p, s, m] =>
    let q ← atomicPtr (x p)
    let one ← if ty.scalar? = some .i64 then constReg (.scalar (.u64 1)) else u32Reg 1
    emit (.atomicRmw r q .iAdd one (← atomicAccess cx s m))
  | .OpAtomicCompareExchange, [_, _, p, s, m, m', v, c] =>
    let q ← atomicPtr (x p)
    emit (.atomicCompareExchange r q (x v) (x c) (← atomicAccess cx s m) (← atomicAccess cx s m'))
  | .OpControlBarrier, [e, s, m] =>
    emit (.controlBarrier (← liftM (cx.table.scope e)) (← liftM (cx.table.scope s))
      (← liftM (cx.table.sem m)))
  | .OpMemoryBarrier, [s, m] =>
    let sem ← liftM (cx.table.sem m)
    if sem.hasAcq || sem.hasRel then emit (.memoryBarrier (← liftM (cx.table.scope s)) sem)
  | .OpGroupNonUniformBallotBitCount, [_, _, s, g, a] =>
    subgroupScope cx s
    emit (.group r (.ballotBitCount (← groupOperation g)) [x a])
  | .OpExtInst, _ :: _ :: set :: o :: args =>
    match cx.table.extSets[set]?, GlslStd450Op.ofWord? o with
    | some "GLSL.std.450", some g => match glslBin? g, glslUn? g, args with
      | some op, _, [a, b] => emit (.bin r op (x a) (x b))
      | _, some op, [a] => emit (.un r op (x a))
      | _, _, [a] => if g = .SAbs then sAbs r ty (x a) else fail (.unsupported s!"GLSL.std.450 {g.name}")
      | _, _, _ => fail (.unsupported s!"GLSL.std.450 {g.name}")
    | some set, _ =>
      if set.startsWith "NonSemantic." then return else fail (.unsupported s!"instruction set {set}")
    | none, _ => fail (.malformed "OpExtInst without a set")
  | o, ws =>
    match ModuleTable.binOp? o, ModuleTable.unOp? ty o, rmwOp? o, groupOp? o, reduceOp? o, ws with
    | some op, _, _, _, _, [_, _, a, b] => emit (.bin r op (x a) (x b))
    | _, some op, _, _, _, [_, _, a] => emit (.un r op (x a))
    | _, _, some op, _, _, [_, _, p, s, m, v] =>
      let q ← atomicPtr (x p)
      emit (.atomicRmw r q op (x v) (← atomicAccess cx s m))
    | _, _, _, some op, _, _ :: _ :: s :: args =>
      subgroupScope cx s
      emit (.group r op (args.map x))
    | _, _, _, _, some op, _ :: _ :: s :: g :: a :: cluster =>
      subgroupScope cx s
      scalarOnly ty
      let n ← match cluster with
        | c :: _ => liftM (cx.table.constNat c)
        | [] => pure 0
      emit (.group r (.arith op (← groupOperation g) n) [x a])
    | _, _, _, _, _, _ => fail (.unsupported s!"{o}")
where
  scalarOnly (t : Ty) : L Unit := do
    if t.scalar?.isNone then fail (.unsupported s!"{i.op} on {t}")
  /-- `max(a, -a)`; the minimum value is its own absolute value. -/
  sAbs (r : Id) (t : Ty) (a : Id) : L Unit := do
    let n ← emitR (.un · .sNegate a)
    let wide := t.component.scalar? = some .i64
    let zero := if wide then Scalar.u64 0 else .u32 0
    let z ← constReg (ModuleTable.ofScalars t (List.replicate t.arity zero))
    if t.scalar?.isSome then
      let c ← emitR (.bin · .sLessThan a z)
      emit (.select r c n a)
    else emit (.bin r .sMax a n)
  fold (r : Id) (xs : List Id) (op : BinOp) : L Unit := do
    match xs with
    | [] => fail (.malformed "empty vector")
    | a :: as => copy r (← as.foldlM (fun acc y => emitR (.bin · op acc y)) a)

/-! ## Functions -/

def renameTerm (fr : Frame) : Term → Term
  | .branch l => .branch (look fr l)
  | .branchCond c t f => .branchCond (look fr c) (look fr t) (look fr f)
  | .returnVal v => .returnVal (look fr v)
  | .switch s d cs => .switch (look fr s) (look fr d) (cs.map fun (k, l) => (k, look fr l))
  | t => t

/-- Show where the default construct of an `OpSwitch` stands among the case constructs, as the order of the blocks has
it: a literal that no case has, and that selects the default anyway, takes that place in the list. `Simt.caseTargets`
reads the order in which case constructs fall through from there. -/
def placeDefault (order : List Id) : Term → Term
  | .switch s d cs =>
    let k := (List.range (cs.length + 1)).find? fun k => cs.all fun c => c.1.toUInt32 != .ofNat k
    match k, if cs.any (·.2 == d) then none else cs.findIdx? fun c => order.idxOf d < order.idxOf c.2 with
    | some k, some i => .switch s d (cs.insertIdx i (.ofNat k, d))
    | _, _ => .switch s d cs
  | t => t

def renameMerge (fr : Frame) : MergeAnn → MergeAnn
  | .none => .none
  | .selectionMerge m => .selectionMerge (look fr m)
  | .loopMerge m c => .loopMerge (look fr m) (look fr c)

def startBlock (b : OpenBlock) : L Unit := modify fun s => { s with cur := b }

/-- Close the current block. -/
def close (merge : MergeAnn) (term : Term) : L Unit := modify fun s =>
  { s with blocks := s.blocks.push ⟨s.cur.label, merge, s.cur.phis, s.cur.body.toList, term⟩ }

/-- Rename the parents of the `OpPhi`s of a block in `own`. -/
def retarget (own : IdSet) (ends : IdMap Id) (b : Block Instr) : Block Instr :=
  if own.contains b.label then
    { b with phis := b.phis.map fun q =>
        { q with incoming := q.incoming.map fun e => (e.1, ends.getD e.2 e.2) } }
  else b

/-- Inline the body of `f`. Its entry block gets label `entry`; returns go to `ret`, or end the
invocation. Gives the returned register, if any, and the label of the block of each return. -/
def inlineFn (cx : Ctx) : Nat → Function → List Id → Id → Option Id → L (List (Id × Id))
  | 0, f, _, _, _ => fail (.unsupported s!"recursion through function {f.id}")
  | fuel + 1, f, args, entry, ret => do
    if f.blocks.isEmpty then fail (.unsupported s!"function {f.id} without a body")
    let params := (f.params.filter (·.op == .OpFunctionParameter)).filterMap (·.resultId?)
    let mut fr : Frame := .ofList (params.zip args)
    for b in f.blocks do
      fr := fr.insert b.id (← if b.id = f.labels.headD 0 then pure entry else fresh)
      for i in b.body do
        if let some r := i.resultId? then fr := fr.insert r (← fresh)
    let mut ends : IdMap Id := {}
    let mut rets : List (Id × Id) := []
    for b in f.blocks do
      let phis ← (b.body.filter (·.op == .OpPhi)).mapM fun i => do
        let r := look fr (i.resultId?.getD 0)
        let ty ← liftM (cx.table.ty (i.resultType?.getD 0))
        if ty matches .ptr .. then fail (.unsupported "OpPhi of pointers")
        setType r ty
        return (⟨r, (pairUp i.argIds).map fun (v, p) => (look fr v, p)⟩ : Phi)
      startBlock { label := look fr b.id, phis }
      for i in b.body do
        if i.op == .OpPhi || isMerge i.op then continue
        else if i.op == .OpFunctionCall then
          let callee ← liftM (need "called function"
            (i.raw.operands[2]?.bind fun x => cx.view.functions.find? (·.id = x)))
          let r := look fr (i.resultId?.getD 0)
          let ty ← liftM (cx.table.ty (i.resultType?.getD 0))
          let inner ← fresh
          let back ← fresh
          close (.selectionMerge back) (.branch inner)
          let rs ← inlineFn cx fuel callee ((i.argIds.drop 1).map (look fr)) inner (some back)
          if ty = .void then startBlock { label := back }
          else
            setType r ty
            startBlock { label := back, phis := [⟨r, rs⟩] }
        else liftInst cx fr i
      let here := (← get).cur.label
      ends := ends.insert b.id here
      let t := b.terminator
      match t.op, ret with
      | .OpReturn, none => close .none .return_
      | .OpReturn, some l => rets := (0, here) :: rets; close .none (.branch l)
      | .OpReturnValue, some l =>
        rets := (look fr (t.argIds.headD 0), here) :: rets
        close .none (.branch l)
      | .OpBranch, _ | .OpBranchConditional, _ | .OpSwitch, _ | .OpUnreachable, _ =>
        if t.op == .OpSwitch then
          if (← typeOf (look fr (t.argIds.headD 0))).scalar?.all (· == .bool) then
            fail (.malformed "OpSwitch on something other than an integer")
        close (renameMerge fr ((b.merge?.map mergeOfInst).getD .none)) (renameTerm fr (placeDefault f.labels (termOfInst t)))
      | o, _ => fail (.unsupported s!"{o}")
    -- a parent block that contained a call ends in the block after the call
    let own : IdSet := .ofList (f.blocks.map fun b => look fr b.id)
    modify fun s => { s with blocks := (s.blocks.toList.map (retarget own ends)).toArray }
    return rets

/-! ## Modules -/

/-- Buffer number of a descriptor. -/
def descriptorIndex (set binding : Nat) : Nat := set * 65536 + binding

def bufferOf (t : ModuleTable) (g : GlobalVar) : Option BufferDesc := match g.sc with
  | .storageBuffer | .uniform =>
    let set := g.deco.set.getD 0
    let binding := g.deco.binding.getD 0
    let sharing := t.vars.toList.filter fun h => h.sc = g.sc && h.deco.set = g.deco.set &&
      h.deco.binding = g.deco.binding
    let cell := if sharing.all (cellOf ·.ty = .u64) then .u64 else .u32
    some ⟨g.sc, set, binding, descriptorIndex set binding, cell, g.ty, g.deco.nonWritable⟩
  | .pushConstant => some ⟨g.sc, 0, 0, 0, cellOf g.ty, g.ty, true⟩
  | .workgroup => some ⟨g.sc, 0, g.id.toNat, g.id.toNat, cellOf g.ty, g.ty, false⟩
  | _ => none

/-- The entry point: function, name. -/
def computeEntry (v : ModuleView) (name : Option String) : M (Id × String) :=
  let all := (v.entryPoints.filter (·.firstOfKind? .ExecutionModel == some 5)).filterMap fun i =>
    (i.firstOfKind? .IdRef).map (·, i.string?.getD "")
  match all.find? fun e => name.all (· == e.2) with
  | some e => .ok e
  | none => .error (.malformed "no such GLCompute entry point")

def localSizeOf (t : ModuleTable) (v : ModuleView) (f : Id) : M (Nat × Nat × Nat) := do
  let const := t.wgSizeConst.bind (t.consts[·]?)
  if let some (.comp [.u32 x, .u32 y, .u32 z]) := const then return (x.toNat, y.toNat, z.toNat)
  for i in v.executionModes do
    match i.op, i.raw.operands.toList with
    | .OpExecutionMode, [g, 17, x, y, z] => if g = f then return (x.toNat, y.toNat, z.toNat)
    | .OpExecutionModeId, [g, 38, x, y, z] =>
      if g = f then return (← t.constNat x, ← t.constNat y, ← t.constNat z)
    | _, _ => pure ()
  .error (.malformed "no LocalSize")

/-- Set up module-scope variables: descriptors point into shared memory, `Private` variables and
built-in inputs are allocated by the first block. -/
def prologue (cx : Ctx) : L (List BuiltInReg × List BufferDesc) := do
  let mut regs : List BuiltInReg := []
  let mut bufs : List BufferDesc := []
  for g in cx.table.vars.toList do
    match bufferOf cx.table g with
    | some b =>
      let p : Ptr := ⟨b.sc, b.index, 0, b.cell⟩
      modify fun s => { s with extra := s.extra.push (g.id, .scalar (.ptr p)) }
      setPtr g.id { sc := b.sc, ty := g.ty, cell := b.cell, coherent := g.deco.coherent || g.coherentBlock }
      if !bufs.any fun c => c.sc = b.sc && c.index = b.index then bufs := bufs ++ [b]
    | none =>
      match g.sc, g.deco.builtIn.bind BuiltInVar.ofBuiltIn with
      | .input, some var =>
        declare g.id .private_ g.ty
        for k in List.range g.ty.arity do
          let r ← fresh
          regs := regs ++ [⟨r, var, k⟩]
          emit (.store (← ptrAt g.id (4 * k)) r {})
      | .private_, _ =>
        declare g.id .private_ g.ty
        if let some v := g.init then storeFrom g.id v {}
      | sc, _ => fail (.unsupported s!"variable {g.id} of type {g.ty} in {repr sc}")
  return (regs, bufs)

/-- Lift the compute entry point `entry?` (or the first one). -/
def lift (v : ModuleView) (spec : ModuleTable.SpecMap := []) (entry? : Option String := none) :
    M LiftedKernel := do
  let table ← ModuleTable.build v spec
  let (id, name) ← computeEntry v entry?
  let localSize ← localSizeOf table v id
  let f ← need "entry function" (v.functions.find? (·.id = id))
  let vulkan := v.memoryModel.raw.operands[1]? = some 3
  if v.memoryModel.raw.operands[0]? ≠ some 0 then throw (.unsupported "physical addressing")
  let cx : Ctx := ⟨table, v, vulkan⟩
  let run : L (List BuiltInReg × List BufferDesc) := do
    let start ← fresh
    startBlock { label := start }
    let r ← prologue cx
    let entry ← fresh
    close .none (.branch entry)
    discard (inlineFn cx (v.functions.length + 1) f [] entry none)
    return r
  let ((builtIns, buffers), s) ← run.run
    { next := v.header.bound, typeOf := table.typeOf, cur := { label := 0 } }
  let undefs := table.undefs.toList.map fun u =>
    let ty := (table.typeOf[u]?).getD .bool
    (u, ModuleTable.ofScalars ty (List.replicate ty.arity .poison))
  return { name, localSize, builtIns, buffers, vulkanMemory := vulkan, prog := ⟨s.blocks.toList⟩
           consts := table.constList.toList ++ undefs ++ s.extra.toList }

/-! ## Instantiation -/

/-- Shape of a dispatch: workgroup counts, and lanes per subgroup. -/
structure Shape where
  groups : Nat × Nat × Nat := (1, 1, 1)
  sgSize : Nat := 32
  deriving Repr, Inhabited

namespace LiftedKernel

variable (k : LiftedKernel)

def wgSize : Nat := k.localSize.1 * k.localSize.2.1 * k.localSize.2.2

/-- Subgroups per workgroup; the last one may be partial. -/
def numSubgroups (sh : Shape) : Nat := (k.wgSize + sh.sgSize - 1) / sh.sgSize

/-- Component `c` of the coordinates of element `i` of a box, first coordinate fastest. -/
def coord (dims : Nat × Nat × Nat) (i c : Nat) : Nat := match c with
  | 0 => i % dims.1
  | 1 => i / dims.1 % dims.2.1
  | _ => i / (dims.1 * dims.2.1) % dims.2.2

/-- Value of a built-in for lane `lane` of subgroup `sg` of workgroup `wg`. Subgroups take local
invocation indices in order. -/
def builtIn (sh : Shape) (wg sg lane : Nat) (v : BuiltInVar) (c : Nat) : Nat :=
  let i := sg * sh.sgSize + lane
  let dim (d : Nat × Nat × Nat) := match c with | 0 => d.1 | 1 => d.2.1 | _ => d.2.2
  match v with
  | .numWorkgroups => dim sh.groups
  | .workgroupSize => dim k.localSize
  | .workgroupId => coord sh.groups wg c
  | .localInvocationId => coord k.localSize i c
  | .globalInvocationId => coord sh.groups wg c * dim k.localSize + coord k.localSize i c
  | .localInvocationIndex => i
  | .subgroupSize => sh.sgSize
  | .numSubgroups => k.numSubgroups sh
  | .subgroupId => sg
  | .subgroupLocalInvocationId => lane

/-- Does the lane exist? -/
def active (sh : Shape) (sg lane : Nat) : Bool := decide (sg * sh.sgSize + lane < k.wgSize)

/-- Initial registers. -/
def regs (sh : Shape) (wg sg lane : Nat) : List (Id × Value) :=
  k.builtIns.map (fun r =>
    (r.reg, .scalar (.u32 (BitVec.ofNat 32 (k.builtIn sh wg sg lane r.var r.comp))))) ++ k.consts

/-- Buffer contents as the host wrote them. -/
def hostBytes (bs : ByteArray) : List (Option (BitVec 8)) := bs.toList.map fun b => some b.toBitVec

/-- Shared memory at the start: host contents of the descriptors, `Workgroup` memory uninitialized. No shader can write
push constants. A descriptor without contents is an error. -/
def memory (host : List (Nat × ByteArray)) (push : ByteArray) : M Mem :=
  k.buffers.mapM fun b => match b.sc with
    | .workgroup => .ok (.ofWords b.sc b.index b.cell (List.replicate (cellCount b.ty b.cell) none))
    | .pushConstant => .ok ⟨b.sc, b.index, hostBytes push, true⟩
    | _ => match host.lookup b.index with
      | some bs => .ok ⟨b.sc, b.index, hostBytes bs, false⟩
      | none => .error (.malformed s!"no contents for binding {b.binding} of set {b.set}")

end LiftedKernel

end LeanSpv.Lift
