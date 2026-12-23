import LeanSpv.Emit.ValidEmit
import LeanSpv.Simt.Interface

/-!
# Compute shaders from SIMT-Step programs (`LeanSpv.Emit.Kernel`)

`emitSimtProg` turns a program and its interface into a complete module with one `GLCompute` entry
point. Types are inferred in dominance order. What SPIR-V cannot express, or what the program leaves
open, is refused with an `EmitError`; nothing is guessed.
-/

namespace LeanSpv.Emit

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Cfg
open LeanSpv.Simt (Instr Prog Scalar ElemTy Builtin Preload Interface BinOp UnOp GroupInstr WideOp ReduceOp
  RmwOp Access)

/-! ## Names -/

/-- SPIR-V types. As a type is its own name, equal types are the same declaration. -/
inductive Ty where
  | void
  | bool
  | uint (width : Nat)
  | vec (elem : Ty) (n : Nat)
  | array (elem : Ty) (count : Nat)
  /-- A runtime array with its stride in bytes. -/
  | runtimeArray (elem : Ty) (stride : Nat)
  /-- A structure with one member at offset 0, decorated `Block`. -/
  | block (member : Ty)
  /-- Two members of the same type: what `OpUMulExtended` returns. -/
  | pair (member : Ty)
  | ptr (sc : StorageClass) (to : Ty)
  /-- `void ()` -/
  | mainFn
  deriving DecidableEq, Repr, Inhabited

/-- Names of results. -/
inductive Name where
  | ty (t : Ty)
  | bool (b : Bool)
  | u32 (v : BitVec 32)
  | u64 (v : BitVec 64)
  | glsl
  | main
  | label (l : Id)
  /-- A register of the program. -/
  | reg (r : Id)
  | buffer (binding : Nat)
  | shared (binding : Nat)
  | input (b : Builtin)
  /-- The vector that a component of a built-in is taken from. -/
  | whole (b : Builtin)
  deriving DecidableEq, Repr, Inhabited

def Ty.key : Ty → UInt64
  | .void => 1
  | .bool => 2
  | .uint w => mixHash 3 (hash w)
  | .vec e n => mixHash (mixHash 4 e.key) (hash n)
  | .array e n => mixHash (mixHash 5 e.key) (hash n)
  | .runtimeArray e n => mixHash (mixHash 6 e.key) (hash n)
  | .block m => mixHash 7 m.key
  | .pair m => mixHash 8 m.key
  | .ptr sc t => mixHash (mixHash 9 (hash sc.toWord)) t.key
  | .mainFn => 10

def Name.key : Name → UInt64
  | .ty t => mixHash 1 t.key
  | .bool b => mixHash 2 (hash b)
  | .u32 v => mixHash 3 (hash v.toNat)
  | .u64 v => mixHash 4 (hash v.toNat)
  | .glsl => 5
  | .main => 6
  | .label l => mixHash 7 (hash l)
  | .reg r => mixHash 8 (hash r)
  | .buffer n => mixHash 9 (hash n)
  | .shared n => mixHash 10 (hash n)
  | .input b => mixHash 11 (hash (reprStr b))
  | .whole b => mixHash 12 (hash (reprStr b))

instance : Hashable Name := ⟨Name.key⟩

/-! ## The emitter -/

/-- What cannot be emitted. -/
inductive EmitError where
  /-- Nothing before this use says what the register is. -/
  | unknownReg (r : Id)
  | badType (what : String) (r : Id)
  | unsupported (what : String)
  | build (e : BuildError Name)
  /-- The binary does not pass the validator of the Vulkan environment, or cannot be lifted. -/
  | invalid
  /-- The lifted binary is not the program (`LeanSpv.Emit.Weld`). -/
  | notWelded
  /-- The program is larger than its compiler takes. -/
  | tooLarge
  deriving Repr, Inhabited

structure Options where
  version : Version := .v1_5
  /-- Declare `VulkanMemoryModel`, and carry the memory operands of `Access` over. -/
  vulkanMemoryModel : Bool := false
  /-- Types of `OpUndef` registers. -/
  undefTypes : List (Id × Ty) := []
  debugNames : Bool := true
  deriving Repr, Inhabited

/-- What a register stands for. -/
structure RegInfo where
  name : Name
  ty   : Ty
  deriving Repr, Inhabited

structure EmitState where
  b       : ModuleBuilder Name := {}
  regs    : Std.HashMap Id RegInfo := {}
  /-- Global variables, for the interface of the entry point. -/
  globals : List Name := []

structure EmitCtx where
  opts : Options
  /-- `Function` variables used as arrays. -/
  arrays : Std.HashSet Id := {}

abbrev EmitM := ReaderT EmitCtx (StateT EmitState (Except EmitError))

namespace EmitM

def modifyB (f : ModuleBuilder Name → ModuleBuilder Name) : EmitM Unit := modify fun s => { s with b := f s.b }

def cap (c : Capability) : EmitM Unit := modifyB (·.addCapability c)

def u32 (n : Nat) : EmitM Name := do
  let v := BitVec.ofNat 32 n
  modifyB fun b => (b.declare (.ty (.uint 32)) .OpTypeInt none [.word 32, .word 0]).declare (.u32 v) .OpConstant
    (some (.ty (.uint 32))) [.word ⟨v⟩]
  return .u32 v

/-- Declare a type, after its parts. -/
def ty : Ty → EmitM Name
  | t@.void => do modifyB (·.declare (.ty t) .OpTypeVoid); return .ty t
  | t@.bool => do modifyB (·.declare (.ty t) .OpTypeBool); return .ty t
  | t@(.uint w) => do
    if w = 64 then cap .Int64
    if w = 16 then cap .Int16
    if w = 8 then cap .Int8
    modifyB (·.declare (.ty t) .OpTypeInt none [.word (.ofNat w), .word 0]); return .ty t
  | t@(.vec e n) => do
    let e ← ty e
    modifyB (·.declare (.ty t) .OpTypeVector none [.ref e, .word (.ofNat n)]); return .ty t
  | t@(.array e n) => do
    let e ← ty e
    let n ← u32 n
    modifyB (·.declare (.ty t) .OpTypeArray none [.ref e, .ref n]); return .ty t
  | t@(.runtimeArray e stride) => do
    let e ← ty e
    if !(← get).b.declared.contains (.ty t) then
      modifyB fun b => (b.declare (.ty t) .OpTypeRuntimeArray none [.ref e]).annotate .OpDecorate
        [.ref (.ty t), .word Decoration.ArrayStride.toWord, .word (.ofNat stride)]
    return .ty t
  | t@(.block m) => do
    let m ← ty m
    if !(← get).b.declared.contains (.ty t) then
      modifyB fun b => ((b.declare (.ty t) .OpTypeStruct none [.ref m]).annotate .OpDecorate
        [.ref (.ty t), .word Decoration.Block.toWord]).annotate .OpMemberDecorate
        [.ref (.ty t), .word 0, .word Decoration.Offset.toWord, .word 0]
    return .ty t
  | t@(.pair m) => do
    let m ← ty m
    modifyB (·.declare (.ty t) .OpTypeStruct none [.ref m, .ref m]); return .ty t
  | t@(.ptr sc e) => do
    let e ← ty e
    modifyB (·.declare (.ty t) .OpTypePointer none [.word sc.toWord, .ref e]); return .ty t
  | t@.mainFn => do
    modifyB fun b => (b.declare (.ty .void) .OpTypeVoid).declare (.ty t) .OpTypeFunction none [.ref (.ty .void)]
    return .ty t

def constant : Scalar → EmitM RegInfo
  | .bool b => do
    let t ← ty .bool
    modifyB (·.declare (.bool b) (if b then .OpConstantTrue else .OpConstantFalse) (some t))
    return ⟨.bool b, .bool⟩
  | .u32 v => return ⟨← u32 v.toNat, .uint 32⟩
  | .u64 v => do
    let t ← ty (.uint 64)
    let lo : UInt32 := ⟨v.setWidth 32⟩
    let hi : UInt32 := ⟨(v >>> 32).setWidth 32⟩
    modifyB (·.declare (.u64 v) .OpConstant (some t) [.word lo, .word hi])
    return ⟨.u64 v, .uint 64⟩
  | .u8 _ | .u16 _ => throw (.unsupported "8- or 16-bit constant")
  | .ptr _ => throw (.unsupported "pointer constant")
  | .poison => throw (.unsupported "undefined constant")

def elem : ElemTy → Ty
  | .u8 => .uint 8
  | .u16 => .uint 16
  | .u32 => .uint 32
  | .u64 => .uint 64

def bind (r : Id) (i : RegInfo) : EmitM Unit := modify fun s => { s with regs := s.regs.insert r i }

def look (r : Id) : EmitM RegInfo := do
  match (← get).regs[r]? with
  | some i => return i
  | none => throw (.unknownReg r)

def ref (r : Id) : EmitM (Arg Name) := return .ref (← look r).name

/-- Emit an instruction that defines register `r`. -/
def define (r : Id) (t : Ty) (op : Opcode) (args : List (Arg Name)) : EmitM Unit := do
  let tn ← ty t
  modifyB (·.push { op, type := some tn, result := some (.reg r), args })
  bind r ⟨.reg r, t⟩

def effect (op : Opcode) (args : List (Arg Name)) : EmitM Unit := modifyB (·.push { op, args })

/-! ### Memory operands -/

/-- Without the Vulkan memory model, `QueueFamily` scope does not exist; `Device` includes it. -/
def scope (s : Scope) : EmitM (Arg Name) := do
  let s := if s = .queueFamily ∧ (← read).opts.vulkanMemoryModel = false then Scope.device else s
  if s = .device ∧ (← read).opts.vulkanMemoryModel then cap .VulkanMemoryModelDeviceScope
  return .ref (← u32 s.toWord.toNat)

def semantics (m : MemSemMask) : EmitM (Arg Name) := return .ref (← u32 m.bits.toNat)

/-- `Memory Operands` of a load (`write = false`) or store. -/
def memoryOperands (sc : StorageClass) (write : Bool) (a : Access) : EmitM (List (Arg Name)) := do
  if !(← read).opts.vulkanMemoryModel || a.isPriv || sc.isInvocationPrivate then return []
  let nonPrivate : UInt32 := 0x20
  if write && a.sem.hasAv then return [.word (nonPrivate ||| 0x8), ← scope a.scope]
  if !write && a.sem.hasVis then return [.word (nonPrivate ||| 0x10), ← scope a.scope]
  return [.word nonPrivate]

/-- Storage class and pointee of a pointer to a scalar. -/
def pointee (r : Id) : EmitM (StorageClass × Ty) := do
  match (← look r).ty with
  | .ptr sc (.uint w) => return (sc, .uint w)
  | _ => throw (.badType "pointer to an integer" r)

/-! ### Instructions -/

inductive BinCode where
  | core (op : Opcode)
  | glsl (op : GlslStd450Op)

/-- The instruction and whether its result is Boolean. -/
def binCode : BinOp → BinCode × Bool
  | .iAdd => (.core .OpIAdd, false)
  | .iSub => (.core .OpISub, false)
  | .iMul => (.core .OpIMul, false)
  | .uDiv => (.core .OpUDiv, false)
  | .uMod => (.core .OpUMod, false)
  | .sDiv => (.core .OpSDiv, false)
  | .sRem => (.core .OpSRem, false)
  | .sMod => (.core .OpSMod, false)
  | .shiftLeftLogical => (.core .OpShiftLeftLogical, false)
  | .shiftRightLogical => (.core .OpShiftRightLogical, false)
  | .shiftRightArithmetic => (.core .OpShiftRightArithmetic, false)
  | .bitwiseAnd => (.core .OpBitwiseAnd, false)
  | .bitwiseOr => (.core .OpBitwiseOr, false)
  | .bitwiseXor => (.core .OpBitwiseXor, false)
  | .iEqual => (.core .OpIEqual, true)
  | .iNotEqual => (.core .OpINotEqual, true)
  | .uLessThan => (.core .OpULessThan, true)
  | .uLessThanEqual => (.core .OpULessThanEqual, true)
  | .uGreaterThan => (.core .OpUGreaterThan, true)
  | .uGreaterThanEqual => (.core .OpUGreaterThanEqual, true)
  | .sLessThan => (.core .OpSLessThan, true)
  | .sLessThanEqual => (.core .OpSLessThanEqual, true)
  | .sGreaterThan => (.core .OpSGreaterThan, true)
  | .sGreaterThanEqual => (.core .OpSGreaterThanEqual, true)
  | .logicalAnd => (.core .OpLogicalAnd, true)
  | .logicalOr => (.core .OpLogicalOr, true)
  | .logicalEqual => (.core .OpLogicalEqual, true)
  | .logicalNotEqual => (.core .OpLogicalNotEqual, true)
  | .uMin => (.glsl .UMin, false)
  | .uMax => (.glsl .UMax, false)
  | .sMin => (.glsl .SMin, false)
  | .sMax => (.glsl .SMax, false)

/-- `t` with Boolean components. -/
def toBool : Ty → Ty
  | .vec _ n => .vec .bool n
  | _ => .bool

/-- `t` with components of `w` bits. -/
def toWidth (w : ElemTy) : Ty → Ty
  | .vec _ n => .vec (elem w) n
  | _ => elem w

def glsl (r : Id) (t : Ty) (op : GlslStd450Op) (args : List (Arg Name)) : EmitM Unit := do
  modifyB (·.importSet .glsl "GLSL.std.450")
  define r t .OpExtInst (.ref .glsl :: .word op.toWord :: args)

def reduceCode : ReduceOp → Opcode
  | .iAdd => .OpGroupNonUniformIAdd
  | .iMul => .OpGroupNonUniformIMul
  | .uMin => .OpGroupNonUniformUMin
  | .uMax => .OpGroupNonUniformUMax
  | .bitwiseAnd => .OpGroupNonUniformBitwiseAnd
  | .bitwiseOr => .OpGroupNonUniformBitwiseOr
  | .bitwiseXor => .OpGroupNonUniformBitwiseXor

def groupOpWord : GroupOp → UInt32
  | .reduce => 0
  | .inclusiveScan => 1
  | .exclusiveScan => 2
  | .clusteredReduce => 3

def groupInst (r : Id) (op : GroupInstr) (args : List Id) : EmitM Unit := do
  cap .GroupNonUniform
  let s ← scope .subgroup
  let ballot : Ty := .vec (.uint 32) 4
  let simple (c : Capability) (o : Opcode) (t : Option Ty) (pre : List (Arg Name)) : EmitM Unit := do
    cap c
    let t : Ty ← match t, args with
      | some t, _ => pure t
      | none, a :: _ => do pure (← look a).ty
      | none, [] => throw (.unsupported "subgroup instruction without operand")
    let xs ← args.mapM ref
    define r t o (s :: (pre ++ xs))
  let count (g : GroupOp) := [Arg.word (groupOpWord g)]
  match op with
  | .elect => simple .GroupNonUniform .OpGroupNonUniformElect (some .bool) []
  | .all => simple .GroupNonUniformVote .OpGroupNonUniformAll (some .bool) []
  | .any => simple .GroupNonUniformVote .OpGroupNonUniformAny (some .bool) []
  | .allEqual => simple .GroupNonUniformVote .OpGroupNonUniformAllEqual (some .bool) []
  | .ballot => simple .GroupNonUniformBallot .OpGroupNonUniformBallot (some ballot) []
  | .ballotBitCount g =>
    simple .GroupNonUniformBallot .OpGroupNonUniformBallotBitCount (some (.uint 32)) (count g)
  | .ballotFindLSB => simple .GroupNonUniformBallot .OpGroupNonUniformBallotFindLSB (some (.uint 32)) []
  | .ballotFindMSB => simple .GroupNonUniformBallot .OpGroupNonUniformBallotFindMSB (some (.uint 32)) []
  | .broadcastFirst => simple .GroupNonUniformBallot .OpGroupNonUniformBroadcastFirst none []
  | .broadcast => simple .GroupNonUniformBallot .OpGroupNonUniformBroadcast none []
  | .quadBroadcast => simple .GroupNonUniformQuad .OpGroupNonUniformQuadBroadcast none []
  | .quadSwap d =>
    let a :: _ := args | throw (.unsupported "subgroup instruction without operand")
    cap .GroupNonUniformQuad
    let v ← look a
    define r v.ty .OpGroupNonUniformQuadSwap [s, .ref v.name, .ref (← u32 d)]
  | .shuffle => simple .GroupNonUniformShuffle .OpGroupNonUniformShuffle none []
  | .shuffleXor => simple .GroupNonUniformShuffle .OpGroupNonUniformShuffleXor none []
  | .shuffleUp => simple .GroupNonUniformShuffleRelative .OpGroupNonUniformShuffleUp none []
  | .shuffleDown => simple .GroupNonUniformShuffleRelative .OpGroupNonUniformShuffleDown none []
  | .arith o g cluster =>
    let a :: _ := args | throw (.unsupported "reduction without operand")
    let v ← look a
    if g = .clusteredReduce then
      cap .GroupNonUniformClustered
      let c ← u32 cluster
      define r v.ty (reduceCode o) [s, .word (groupOpWord g), .ref v.name, .ref c]
    else
      cap .GroupNonUniformArithmetic
      define r v.ty (reduceCode o) [s, .word (groupOpWord g), .ref v.name]

def rmwCode : RmwOp → Opcode
  | .iAdd => .OpAtomicIAdd
  | .iSub => .OpAtomicISub
  | .exchange => .OpAtomicExchange
  | .uMin => .OpAtomicUMin
  | .uMax => .OpAtomicUMax
  | .and => .OpAtomicAnd
  | .or => .OpAtomicOr
  | .xor => .OpAtomicXor

/-- The part of the semantics that applies when a comparison fails: no release. -/
def unequalSemantics (m : MemSemMask) : MemSemMask :=
  let rest := m.bits &&& ~~~(MemSemMask.release.bits ||| MemSemMask.acquireRelease.bits ||| MemSemMask.makeAvailable.bits)
  if m.has .acquireRelease then ⟨rest ||| MemSemMask.acquire.bits⟩
  else if rest &&& MemSemMask.acquire.bits = 0 then .none else ⟨rest⟩

def atomic64 (t : Ty) : EmitM Unit := do if t = .uint 64 then cap .Int64Atomics

def wideCode : WideOp → Opcode
  | .iAddCarry => .OpIAddCarry
  | .iSubBorrow => .OpISubBorrow
  | .sMulExtended => .OpSMulExtended

def instr : Instr → EmitM Unit
  | .undef r => do
    match (← read).opts.undefTypes.lookup r with
    | some t => define r t .OpUndef []
    | none => throw (.unsupported s!"OpUndef without a type for register {r}")
  | .variable .. => pure ()  -- emitted at the start of the entry block
  | .bin r op a b => do
    let x ← look a
    let y ← look b
    let (code, isBool) := binCode op
    let t := if isBool then toBool x.ty else x.ty
    match code with
    | .core o => define r t o [.ref x.name, .ref y.name]
    | .glsl o => glsl r t o [.ref x.name, .ref y.name]
  | .un r op a => do
    let x ← look a
    match op with
    | .sNegate => define r x.ty .OpSNegate [.ref x.name]
    | .not => define r x.ty .OpNot [.ref x.name]
    | .logicalNot => define r x.ty .OpLogicalNot [.ref x.name]
    | .bitCount => define r (toWidth .u32 x.ty) .OpBitCount [.ref x.name]
    | .bitReverse => define r x.ty .OpBitReverse [.ref x.name]
    | .uConvert w => define r (toWidth w x.ty) .OpUConvert [.ref x.name]
    | .sConvert w => define r (toWidth w x.ty) .OpSConvert [.ref x.name]
    | .findILsb => glsl r x.ty .FindILsb [.ref x.name]
    | .findUMsb => glsl r x.ty .FindUMsb [.ref x.name]
    | .findSMsb => glsl r x.ty .FindSMsb [.ref x.name]
  | .select r c a b => do
    define r (← look a).ty .OpSelect [← ref c, ← ref a, ← ref b]
  | .uMulExtended r a b => do
    define r (.pair (← look a).ty) .OpUMulExtended [← ref a, ← ref b]
  | .compositeConstruct r xs => do
    let x :: _ := xs | throw (.unsupported "empty composite")
    define r (.vec (← look x).ty xs.length) .OpCompositeConstruct (← xs.mapM ref)
  | .compositeExtract r a i => do
    match (← look a).ty with
    | .vec e _ | .pair e => define r e .OpCompositeExtract [← ref a, .word (.ofNat i)]
    | _ => throw (.badType "vector or pair" a)
  | .accessChain r base index => do
    let b ← look base
    match b.ty with
    | .ptr sc (.block (.runtimeArray e _)) =>
      define r (.ptr sc e) .OpAccessChain [.ref b.name, .ref (← u32 0), ← ref index]
    | .ptr sc (.array e _) => define r (.ptr sc e) .OpAccessChain [.ref b.name, ← ref index]
    | _ => throw (.badType "pointer to an array" base)
  | .ptrChain .. => throw (.unsupported "ptrChain: byte offsets have no form in logical addressing")
  | .arrayLength r p offset stride => do
    let b ← look p
    match b.ty with
    | .ptr _ (.block (.runtimeArray _ s)) =>
      if offset = 0 ∧ stride = s then define r (.uint 32) .OpArrayLength [.ref b.name, .word 0]
      else throw (.unsupported "arrayLength with another layout than the buffer's")
    | _ => throw (.badType "storage buffer" p)
  | .bitFieldInsert r base ins offset count => do
    define r (← look base).ty .OpBitFieldInsert [← ref base, ← ref ins, ← ref offset, ← ref count]
  | .bitFieldExtract r signed base offset count => do
    define r (← look base).ty (if signed then .OpBitFieldSExtract else .OpBitFieldUExtract)
      [← ref base, ← ref offset, ← ref count]
  | .load r p acc => do
    let (sc, t) ← pointee p
    if acc.atomic then
      atomic64 t
      define r t .OpAtomicLoad [← ref p, ← scope acc.scope, ← semantics acc.sem]
    else define r t .OpLoad ((← ref p) :: (← memoryOperands sc false acc))
  | .store p v acc => do
    let (sc, t) ← pointee p
    if acc.atomic then
      atomic64 t
      effect .OpAtomicStore [← ref p, ← scope acc.scope, ← semantics acc.sem, ← ref v]
    else effect .OpStore ((← ref p) :: (← ref v) :: (← memoryOperands sc true acc))
  | .atomicRmw r p op v acc => do
    let (_, t) ← pointee p
    atomic64 t
    define r t (rmwCode op) [← ref p, ← scope acc.scope, ← semantics acc.sem, ← ref v]
  | .atomicCompareExchange r p v cmp acc => do
    let (_, t) ← pointee p
    atomic64 t
    define r t .OpAtomicCompareExchange [← ref p, ← scope acc.scope, ← semantics acc.sem,
      ← semantics (unequalSemantics acc.sem), ← ref v, ← ref cmp]
  | .copyObject r a => do define r (← look a).ty .OpCopyObject [← ref a]
  | .bitcast r a to => do
    match to with
    | [] => throw (.unsupported "bitcast to nothing")
    | t :: ts =>
      if ts.any (· ≠ t) then throw (.unsupported "bitcast to components of different types")
      define r (if ts.isEmpty then elem t else .vec (elem t) to.length) .OpBitcast [← ref a]
  | .compositeInsert r x a i => do
    define r (← look a).ty .OpCompositeInsert [← ref x, ← ref a, .word (.ofNat i)]
  | .vectorShuffle r a b ks => do
    match (← look a).ty with
    | .vec e _ => define r (.vec e ks.length) .OpVectorShuffle ((← ref a) :: (← ref b) :: ks.map .word)
    | _ => throw (.badType "vector" a)
  | .vectorExtractDynamic r a i => do
    match (← look a).ty with
    | .vec e _ => define r e .OpVectorExtractDynamic [← ref a, ← ref i]
    | _ => throw (.badType "vector" a)
  | .vectorInsertDynamic r a x i => do
    define r (← look a).ty .OpVectorInsertDynamic [← ref a, ← ref x, ← ref i]
  | .wide r op a b => do define r (.pair (← look a).ty) (wideCode op) [← ref a, ← ref b]
  | .loadComposite .. | .storeComposite .. | .copyMemory .. =>
    throw (.unsupported "composite memory access: byte offsets have no form in logical addressing")
  | .convertUToPtr .. | .convertPtrToU .. => throw (.unsupported "physical addressing")
  | .call .. => throw (.unsupported "function call")
  | .group r op args => groupInst r op args
  | .controlBarrier exec mem sem => do
    effect .OpControlBarrier [← scope exec, ← scope mem, ← semantics sem]
  | .memoryBarrier s sem => do effect .OpMemoryBarrier [← scope s, ← semantics sem]

/-! ### Interface -/

def builtinWord : Builtin → BuiltIn × Option Nat
  | .localInvocationIndex => (.LocalInvocationIndex, none)
  | .globalInvocationIdX => (.GlobalInvocationId, some 0)
  | .workgroupIdX => (.WorkgroupId, some 0)
  | .subgroupInvocationId => (.SubgroupLocalInvocationId, none)
  | .subgroupSize => (.SubgroupSize, none)

def globalVar (x : Name) (sc : StorageClass) (t : Ty) (name : String) : EmitM Unit := do
  let p ← ty (.ptr sc t)
  if !(← get).b.declared.contains x then
    modifyB (·.declare x .OpVariable (some p) [.word sc.toWord])
    modify fun s => { s with globals := x :: s.globals }
    if (← read).opts.debugNames then modifyB (·.name x name)

/-- Declare what a preloaded register stands for. -/
def preload : Id × Preload → EmitM Unit
  | (r, .const c) => do bind r (← constant c)
  | (r, .buffer n t) => do
    let e := elem t
    let bt : Ty := .block (.runtimeArray e t.bytes)
    if t = .u8 then cap .StorageBuffer8BitAccess
    if t = .u16 then cap .StorageBuffer16BitAccess
    if !(← get).b.declared.contains (.buffer n) then
      globalVar (.buffer n) .storageBuffer bt s!"buffer{n}"
      modifyB fun b => (b.annotate .OpDecorate
        [.ref (.buffer n), .word Decoration.DescriptorSet.toWord, .word 0]).annotate .OpDecorate
        [.ref (.buffer n), .word Decoration.Binding.toWord, .word (.ofNat n)]
    bind r ⟨.buffer n, .ptr .storageBuffer bt⟩
  | (r, .shared n t count) => do
    globalVar (.shared n) .workgroup (.array (elem t) count) s!"shared{n}"
    bind r ⟨.shared n, .ptr .workgroup (.array (elem t) count)⟩
  | (r, .builtin b) => do
    let (w, component) := builtinWord b
    let t : Ty := if component.isSome then .vec (.uint 32) 3 else .uint 32
    if !(← get).b.declared.contains (.input b) then
      globalVar (.input b) .input t s!"gl_{w.name}"
      modifyB (·.annotate .OpDecorate [.ref (.input b), .word Decoration.BuiltIn.toWord, .word w.toWord])
    match b with
    | .subgroupInvocationId | .subgroupSize => cap .GroupNonUniform
    | _ => pure ()
    bind r ⟨.reg r, .uint 32⟩

/-- Load the built-ins at the start of the entry block. -/
def loadBuiltin : Id × Preload → EmitM Unit
  | (r, .builtin b) => do
    match (builtinWord b).2 with
    | none => define r (.uint 32) .OpLoad [.ref (.input b)]
    | some i =>
      let v : Ty := .vec (.uint 32) 3
      let t ← ty v
      -- registers with the same built-in each load it; the vector is named after the first
      if !(← get).b.declared.contains (.whole b) then
        modify fun s => { s with b.declared := s.b.declared.insert (.whole b) }
        modifyB (·.push { op := .OpLoad, type := some t, result := some (.whole b), args := [.ref (.input b)] })
      define r (.uint 32) .OpCompositeExtract [.ref (.whole b), .word (.ofNat i)]
  | _ => pure ()

/-- `Function` variables stand at the start of the entry block. -/
def functionVar : Instr → EmitM Unit
  | .variable r sc t count => do
    if sc ≠ .function then throw (.unsupported "variable of another storage class than Function in a body")
    let e := elem t
    let to := if (← read).arrays.contains r then .array e count else e
    if !(← read).arrays.contains r && count ≠ 1 then throw (.unsupported "array accessed without a chain")
    define r (.ptr .function to) .OpVariable [.word sc.toWord]
  | _ => pure ()

/-! ### Blocks -/

def phi (p : Phi) (t : Ty) : EmitM Unit := do
  let args ← p.incoming.mapM fun (v, l) => do
    -- a value from a back edge is defined later: refer to it by name
    let n := match (← get).regs[v]? with
      | some i => i.name
      | none => .reg v
    return [Arg.ref n, .ref (.label l)]
  define p.result t .OpPhi args.flatten

/-- The type of a phi is that of an operand that is already known. -/
def phiType (p : Phi) : EmitM Ty := do
  let regs := (← get).regs
  match p.incoming.findSome? fun (v, _) => regs[v]? with
  | some i => return i.ty
  | none => throw (.unknownReg p.result)

def merge : MergeAnn → EmitM Unit
  | .none => pure ()
  | .selectionMerge m => effect .OpSelectionMerge [.ref (.label m), .word 0]
  | .loopMerge m c => effect .OpLoopMerge [.ref (.label m), .ref (.label c), .word 0]

def term : Term → EmitM Unit
  | .branch l => effect .OpBranch [.ref (.label l)]
  | .branchCond c t f => do effect .OpBranchConditional [← ref c, .ref (.label t), .ref (.label f)]
  | .switch s d cs => do
    -- case literals are as wide as the selector
    let wide := (← look s).ty = .uint 64
    if !wide && cs.any (2 ^ 32 ≤ ·.1.toNat) then throw (.unsupported "case literal wider than the selector")
    let targets := cs.flatMap fun (v, l) =>
      Arg.word v.toUInt32 :: (if wide then [.word (v >>> 32).toUInt32] else []) ++ [.ref (Name.label l)]
    effect .OpSwitch ((← ref s) :: .ref (.label d) :: targets)
  | .return_ => effect .OpReturn []
  | .returnVal _ => throw (.unsupported "function result")
  | .unreachable => effect .OpUnreachable []

def block (atStart : EmitM Unit) (b : Block Instr) : EmitM Unit := do
  modifyB (·.push { op := .OpLabel, result := some (.label b.label) })
  let ts ← b.phis.mapM fun p => return (p, ← phiType p)
  ts.forM fun (p, t) => phi p t
  atStart
  b.body.forM instr
  merge b.merge
  term b.term

end EmitM

/-- Blocks in an order in which dominators come first: reverse postorder, merge blocks last. Blocks no
path reaches follow in program order. -/
def blockOrder (g : Prog) : List (Block Instr) :=
  let rec visit : Nat → List (Id × List Id) → List Id → List Id → List Id
    | 0, _, _, post => post
    | _ + 1, [], _, post => post
    | n + 1, (l, []) :: st, seen, post => visit n st seen (l :: post)
    | n + 1, (l, s :: ss) :: st, seen, post =>
      if seen.contains s then visit n ((l, ss) :: st) seen post
      else visit n ((s, next s) :: (l, ss) :: st) (s :: seen) post
  let edges := (g.labels.map fun l => (g.structSucc l).length + 2).sum
  let order := visit (edges + 1) [(g.entry, next g.entry)] [g.entry] []
  order.filterMap g.block? ++ g.blocks.filter fun b => !order.contains b.label
where
  next (l : Id) : List Id := (g.mergeOf l).toList ++ (g.contOf l).toList ++ (g.succs l).reverse

open EmitM in
/-- Emit the whole module. The sections of the builder keep it in the order of §2.4. -/
def emitAll (i : Interface) (g : Prog) : EmitM Unit := do
  let opts := (← read).opts
  modifyB fun b => { b with version := opts.version }
  cap .Shader
  if opts.vulkanMemoryModel then cap .VulkanMemoryModel
  modifyB fun b => { b with memoryModel := #[{ op := .OpMemoryModel, args := [
    .word AddressingModel.Logical.toWord,
    .word (if opts.vulkanMemoryModel then MemoryModel.Vulkan else MemoryModel.GLSL450).toWord] }] }
  i.preloads.forM preload
  let void ← ty .void
  let fn ← ty .mainFn
  if opts.debugNames then modifyB (·.name .main "main")
  modifyB (·.push { op := .OpFunction, type := some void, result := some .main, args := [.word 0, .ref fn] })
  match blockOrder g with
  | [] => throw (.unsupported "program without blocks")
  | e :: bs =>
    block (do g.blocks.forM (·.body.forM functionVar); i.preloads.forM loadBuiltin) e
    bs.forM (block (pure ()))
  modifyB (·.push { op := .OpFunctionEnd })
  let globals := (← get).globals.reverse
  let (x, y, z) := i.localSize
  let entry : SInst Name := {
    op := .OpEntryPoint
    args := .word ExecutionModel.GLCompute.toWord :: .ref .main :: .str "main" :: globals.map .ref }
  let mode : SInst Name := {
    op := .OpExecutionMode
    args := .ref .main :: .word ExecutionMode.LocalSize.toWord :: [x, y, z].map fun n => .word (.ofNat n) }
  modifyB fun b => { b with entryPoints := #[entry], executionModes := #[mode] }

/-- Variables that some access chain indexes. -/
def indexedVars (g : Prog) : Std.HashSet Id :=
  g.blocks.foldl (fun s b => b.body.foldl (fun s i => match i with
    | .accessChain _ b _ => s.insert b
    | _ => s) s) {}

/-- The builder holding the module of a program. -/
def buildSimtProg (i : Interface) (g : Prog) (opts : Options := {}) : Except EmitError (ModuleBuilder Name) :=
  match (emitAll i g).run { opts, arrays := indexedVars g } |>.run {} with
  | .error e => .error e
  | .ok ((), s) => .ok s.b

/-- A standalone compute shader for a program. -/
def emitSimtProg (i : Interface) (g : Prog) (opts : Options := {}) : Except EmitError RawModule :=
  match buildSimtProg i g opts with
  | .error e => .error e
  | .ok b => match b.buildRawModule with
    | .error e => .error (.build e)
    | .ok m => .ok m

/-- What is emitted has a binary encoding that decodes to it, and unique, bounded result ids. -/
theorem emitSimtProg_valid {i : Interface} {g : Prog} {opts : Options} {m : RawModule}
    (h : emitSimtProg i g opts = .ok m) :
    RawModuleWf m ∧ (∀ e, decodeBytes (encodeBytes e m) = .ok (e, m)) ∧ (resultIds m).Nodup ∧
      ∀ i ∈ resultIds m, 0 < i ∧ i < m.header.bound := by
  unfold emitSimtProg at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hb
      cases h
      exact ⟨buildRawModule_wf hb, buildRawModule_decodeBytes hb, buildRawModule_ids_unique_and_bounded hb⟩

#leanspv_verify_axioms emitSimtProg_valid

end LeanSpv.Emit
