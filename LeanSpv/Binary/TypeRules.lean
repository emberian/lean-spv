import LeanSpv.Binary.Vulkan

/-!
# Type rules (`LeanSpv.Binary.TypeRules`)

The typing of SPIR-V instructions, for modules of any numeric types. Two types are the same if they have the same
`<id>`, as SPIR-V defines it. `ruleOf` assigns a rule to an opcode and `Rule.Holds` says what the rule asks; both are
statements to read, and `Rule.Holds` is decidable. Opcodes without a rule (images, matrices, ray queries, cooperative
matrices, …) are refused, not skipped.
-/

namespace LeanSpv.Binary

open LeanSpv.Core LeanSpv.Grammar

-- Decide `∀ x ∈ l, P x` by looking at `l`, not at all 2 ^ 32 ids.
attribute [-instance] UInt32.instDecidableForall UInt32.instDecidableExists

/-! ## Types -/

/-- A type declaration; components are the ids of their types. -/
inductive TyDecl where
  | void
  | bool
  | int (width : Nat) (signed : Bool)
  | float (width : Nat)
  | vector (elem : Id) (count : Nat)
  /-- The length is `none` if it is the result of an `OpSpecConstantOp`. -/
  | array (elem : Id) (length : Option Nat)
  | runtimeArray (elem : Id)
  | struct (members : List Id)
  | pointer (sc : Core.StorageClass) (pointee : Id)
  | function (ret : Id) (params : List Id)
  /-- Matrices, images, samplers and other types that no rule here looks into. -/
  | other (op : Opcode)
  deriving DecidableEq, Repr, Inhabited

inductive NumKind where
  | bool | int | float
  deriving DecidableEq, Repr, Inhabited

/-- A numeric or Boolean scalar or vector. -/
structure Num where
  kind   : NumKind
  width  : Nat := 0
  signed : Bool := false
  isVec  : Bool := false
  count  : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- What the module says about its ids. -/
structure TypeEnv where
  types    : IdMap TyDecl := {}
  /-- Type of each typed result. -/
  typeOf   : IdMap Id := {}
  /-- Function type of each function. -/
  fnTypes  : IdMap Id := {}
  /-- Values of the `OpConstant`s of integer type. -/
  constNat : IdMap Nat := {}
  /-- All constants, with specialization constants and module-level undefined values. -/
  consts   : IdSet := {}
  extSets  : IdMap String := {}
  /-- `Int64Atomics` is declared. -/
  atomics64 : Bool := false

namespace TypeEnv

def scalar? : TyDecl → Option Num
  | .bool => some { kind := .bool }
  | .int w s => some { kind := .int, width := w, signed := s }
  | .float w => some { kind := .float, width := w }
  | _ => none

/-- The type `t` as a scalar or vector. -/
def num? (Γ : TypeEnv) (t : Id) : Option Num := match Γ.types[t]? with
  | some (.vector e n) => ((Γ.types[e]?).bind scalar?).map fun k => { k with isVec := true, count := n }
  | some d => scalar? d
  | none => none

/-- The type of the value `x` as a scalar or vector. -/
def valueNum? (Γ : TypeEnv) (x : Id) : Option Num := (Γ.typeOf[x]?).bind Γ.num?

/-- The type of the value `x`. -/
def declOf? (Γ : TypeEnv) (x : Id) : Option TyDecl := (Γ.typeOf[x]?).bind (Γ.types[·]?)

/-- The member an index leads to. A structure needs a constant index. -/
def step? (Γ : TypeEnv) (t i : Id) : Option Id := match Γ.types[t]? with
  | some (.vector e _) | some (.array e _) | some (.runtimeArray e) => some e
  | some (.struct ms) => (Γ.constNat[i]?).bind (ms[·]?)
  | _ => none

def walk? (Γ : TypeEnv) : Id → List Id → Option Id
  | t, [] => some t
  | t, i :: is => (Γ.step? t i).bind (Γ.walk? · is)

/-- The member a literal index leads to, within bounds. -/
def literalStep? (Γ : TypeEnv) (t : Id) (i : Nat) : Option Id := match Γ.types[t]? with
  | some (.vector e n) | some (.array e (some n)) => if i < n then some e else none
  | some (.struct ms) => ms[i]?
  | _ => none

def literalWalk? (Γ : TypeEnv) : Id → List UInt32 → Option Id
  | t, [] => some t
  | t, i :: is => (Γ.literalStep? t i.toNat).bind (Γ.literalWalk? · is)

/-- Types that `OpCopyLogical` may convert: equal up to the declarations of arrays and structures. -/
def matching (Γ : TypeEnv) : Nat → Id → Id → Bool
  | 0, a, b => a == b
  | fuel + 1, a, b => a == b || match Γ.types[a]?, Γ.types[b]? with
    | some (.array e n), some (.array f m) => n == m && Γ.matching fuel e f
    | some (.struct ms), some (.struct ns) => ms.length == ns.length && (ms.zip ns).all fun p => Γ.matching fuel p.1 p.2
    | _, _ => false

end TypeEnv

/-! ## Statements about operands -/

/-- `o` is something that satisfies `P`. -/
def Holds {α : Type} (o : Option α) (P : α → Prop) : Prop := ∃ a, o = some a ∧ P a

instance instDecidableHolds {α : Type} {P : α → Prop} [DecidablePred P] : ∀ o : Option α, Decidable (Holds o P)
  | none => .isFalse fun ⟨_, h, _⟩ => by cases h
  | some a => decidable_of_iff (P a) ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

/-- Decide a statement made of `Holds`, connectives and case distinctions. -/
macro "decide_cases" : tactic => `(tactic| repeat' first
  | infer_instance
  | (refine @instDecidableHolds _ _ ?_ _; intro; dsimp only)
  | refine @instDecidableAnd _ _ ?_ ?_
  | refine @instDecidableOr _ _ ?_ ?_
  | refine @instDecidableForall _ _ ?_ ?_
  | split)

/-- Same number of components. -/
def Num.SameDim (a b : Num) : Prop := a.isVec = b.isVec ∧ a.count = b.count
instance (a b : Num) : Decidable (a.SameDim b) := inferInstanceAs (Decidable (_ ∧ _))

section
variable (Γ : TypeEnv)

def IsInt (x : Id) : Prop := Holds (Γ.valueNum? x) fun n => n.kind = .int ∧ n.isVec = false
def IsUInt32 (x : Id) : Prop := Holds (Γ.valueNum? x) fun n => n = { kind := .int, width := 32 }
def IsBool (x : Id) : Prop := Holds (Γ.valueNum? x) fun n => n = { kind := .bool }
def IsBallot (x : Id) : Prop := Holds (Γ.valueNum? x) fun n => n = { kind := .int, width := 32, isVec := true, count := 4 }
def HasType (x t : Id) : Prop := Γ.typeOf[x]? = some t

/-- `x` is an integer constant with one of these values. -/
def IsConst (x : Id) (P : Nat → Prop) : Prop := Holds Γ.constNat[x]? P

instance (x : Id) : Decidable (IsInt Γ x) := by unfold IsInt; infer_instance
instance (x : Id) : Decidable (IsUInt32 Γ x) := by unfold IsUInt32; infer_instance
instance (x : Id) : Decidable (IsBool Γ x) := by unfold IsBool; infer_instance
instance (x : Id) : Decidable (IsBallot Γ x) := by unfold IsBallot; infer_instance
instance (x t : Id) : Decidable (HasType Γ x t) := by unfold HasType; infer_instance
instance (x : Id) (P : Nat → Prop) [DecidablePred P] : Decidable (IsConst Γ x P) := by unfold IsConst; infer_instance

/-- A memory scope Vulkan knows: `Device`, `Workgroup`, `Subgroup`, `Invocation`, `QueueFamily`. -/
def MemoryScope (x : Id) : Prop := IsConst Γ x (· ∈ [1, 2, 3, 4, 5])

/-- A memory scope that synchronizes, for atomics and barriers: `Device`, `Workgroup`, `Subgroup`, `QueueFamily`. -/
def SyncMemoryScope (x : Id) : Prop := IsConst Γ x (· ∈ [1, 2, 3, 5])

/-- `MakeAvailable` comes with a release, `MakeVisible` with an acquire
(VUID-StandaloneSpirv-MemorySemantics-10872 and 10873). -/
def AvVisOrdered (m : Nat) : Prop := (m &&& 0x2000 ≠ 0 → m &&& 0xc ≠ 0) ∧ (m &&& 0x4000 ≠ 0 → m &&& 0xa ≠ 0)

/-- Memory semantics of an atomic operation: at most one ordering, which is not `SequentiallyConsistent` and not in
`banned`, and which comes with a storage class Vulkan knows (`UniformMemory`, `WorkgroupMemory`, `ImageMemory`,
`OutputMemory`). -/
def Semantics (x : Id) (banned : Nat) : Prop := IsConst Γ x fun m =>
  m &&& 0x1e ∈ [0, 2, 4, 8] ∧ m &&& 0x1e &&& banned = 0 ∧ (m &&& 0x1e ≠ 0 → m &&& 0x1940 ≠ 0) ∧ AvVisOrdered m

/-- Semantics of a barrier: an ordering with a storage class, or nothing if `optional`. -/
def BarrierSemantics (x : Id) (optional : Bool) : Prop := IsConst Γ x fun m =>
  m &&& 0x1e ∈ [2, 4, 8] ∧ m &&& 0x1940 ≠ 0 ∧ AvVisOrdered m ∨ optional = true ∧ m = 0

/-- Memory operands: the mask, the alignment, and the scope of `MakePointerAvailable` or `MakePointerVisible`. The
first is for writes and the second for reads, and both need `NonPrivatePointer`. Accesses through physical addresses
state their alignment. -/
def MemoryOperands (write physical : Bool) : List UInt32 → Prop
  | [] => physical = false
  | mask :: rest =>
    let scopes := rest.drop (if mask &&& 2 ≠ 0 then 1 else 0)
    let sync := if write then mask &&& 8 ≠ 0 else mask &&& 0x10 ≠ 0
    (physical = true → mask &&& 2 ≠ 0) ∧ (if write then mask &&& 0x10 = 0 else mask &&& 8 = 0) ∧
      (sync → mask &&& 0x20 ≠ 0 ∧ scopes ≠ [] ∧ ∀ s ∈ scopes, MemoryScope Γ s)

/-- One set of memory operands for both accesses of `OpCopyMemory`: availability is for the write, visibility for the
read. -/
def CopyOperands : List UInt32 → Prop
  | [] => True
  | mask :: rest =>
    let scopes := rest.drop (if mask &&& 2 ≠ 0 then 1 else 0)
    (mask &&& 0x18 ≠ 0 → mask &&& 0x20 ≠ 0) ∧ (∀ s ∈ scopes, MemoryScope Γ s) ∧
      scopes.length = (if mask &&& 8 ≠ 0 then 1 else 0) + if mask &&& 0x10 ≠ 0 then 1 else 0

instance (x : Id) : Decidable (MemoryScope Γ x) := by unfold MemoryScope; infer_instance
instance (x : Id) : Decidable (SyncMemoryScope Γ x) := by unfold SyncMemoryScope; infer_instance
instance (m : Nat) : Decidable (AvVisOrdered m) := by unfold AvVisOrdered; infer_instance
instance : ∀ ws, Decidable (CopyOperands Γ ws)
  | [] => inferInstanceAs (Decidable True)
  | mask :: rest => by unfold CopyOperands; dsimp only; infer_instance
instance (x : Id) (b : Nat) : Decidable (Semantics Γ x b) := by unfold Semantics; infer_instance
instance (x : Id) (b : Bool) : Decidable (BarrierSemantics Γ x b) := by unfold BarrierSemantics; infer_instance
instance (w p : Bool) : ∀ ws, Decidable (MemoryOperands Γ w p ws)
  | [] => inferInstanceAs (Decidable (_ = _))
  | mask :: rest => by unfold MemoryOperands; cases w <;> dsimp only <;> infer_instance

/-- `p` points to a `q` in storage class `sc`. -/
def PointsTo (p : Id) (P : Core.StorageClass → Id → Prop) : Prop :=
  Holds (Γ.declOf? p) fun | .pointer sc q => P sc q | _ => False

instance (p : Id) (P : Core.StorageClass → Id → Prop) [∀ a b, Decidable (P a b)] : Decidable (PointsTo Γ p P) := by
  unfold PointsTo
  decide_cases

/-- The invocations may not write to these. -/
def readOnly (sc : Core.StorageClass) : Bool := sc == .uniformConstant || sc == .input || sc == .pushConstant

/-- Where Vulkan has atomic operations. -/
def atomicClass (sc : Core.StorageClass) : Bool :=
  sc == .uniform || sc == .storageBuffer || sc == .workgroup || sc == .image || sc == .physicalStorageBuffer

/-- An atomic access to a scalar of type `t` of kind `k`. -/
def AtomicTarget (p t : Id) (k : NumKind) : Prop :=
  PointsTo Γ p (fun sc q => atomicClass sc = true ∧ q = t) ∧
    Holds (Γ.num? t) fun n => n.kind = k ∧ n.isVec = false ∧ n.width ∈ (if k = .int then [32, 64] else [16, 32, 64]) ∧
      (k = .int ∧ n.width = 64 → Γ.atomics64 = true)

instance (p t : Id) (k : NumKind) : Decidable (AtomicTarget Γ p t k) := by unfold AtomicTarget; infer_instance

/-- Bits of a scalar or vector without Booleans, or of a physical address. -/
def bitSize? (t : Id) : Option Nat := match Γ.types[t]? with
  | some (.pointer .physicalStorageBuffer _) => some 64
  | _ => (Γ.num? t).bind fun n => if n.kind = .bool then none else some (n.width * n.count)

end

/-! ## Rules -/

/-- The kinds of typing rule. The names of the opcodes are in `ruleOf`. -/
inductive Rule where
  /-- Integer operands with the dimension and width of the result, whose signedness may differ. -/
  | ints (arity : Nat)
  /-- Unsigned operands of the type of the result. -/
  | unsigned2
  | floats (arity : Nat)
  | shift
  | bitInsert | bitExtract | bitReverse | bitCount
  | bools (arity : Nat)
  | anyAll
  | compareInts | compareFloats | testFloat
  /-- Between numbers of these kinds and equal dimension; `u` if the result must be unsigned, `differ` if the widths
  must. -/
  | convert (source target : NumKind) (u differ : Bool)
  | bitcast | pointerToInt | intToPointer
  | select
  /-- The result is a pair of the operand type. -/
  | extended (unsignedOnly : Bool)
  | dot | scale
  | construct | extract | insert | shuffle | extractDynamic | insertDynamic
  | copyObject | copyLogical
  | load | store | copyMemory | accessChain | arrayLength | variable
  /-- An atomic operation with `values` operands of the type of the result. -/
  | atomic (kind : NumKind) (values : Nat)
  | atomicLoad | atomicStore | atomicExchange | atomicCompare
  | elect | vote | voteEqual | ballot | inverseBallot | ballotBit | ballotCount | ballotFind
  | broadcast | broadcastFirst | laneShuffle
  | groupArith (kind : NumKind) (unsignedOnly : Bool)
  | controlBarrier | memoryBarrier
  | phi | branchConditional | switch | return_ | returnValue
  | call | extInst
  | undef
  /-- Nothing to check: no operand has a type. -/
  | none_
  deriving DecidableEq, Repr, Inhabited

/-- The rule of each opcode that can stand in a block. -/
def ruleOf : Opcode → Option Rule
  | .OpIAdd | .OpISub | .OpIMul | .OpSDiv | .OpSRem | .OpSMod | .OpBitwiseOr | .OpBitwiseXor | .OpBitwiseAnd => some (.ints 2)
  | .OpUDiv | .OpUMod => some .unsigned2
  | .OpSNegate | .OpNot => some (.ints 1)
  | .OpFAdd | .OpFSub | .OpFMul | .OpFDiv | .OpFRem | .OpFMod => some (.floats 2)
  | .OpFNegate => some (.floats 1)
  | .OpShiftLeftLogical | .OpShiftRightLogical | .OpShiftRightArithmetic => some .shift
  | .OpBitFieldInsert => some .bitInsert
  | .OpBitFieldSExtract | .OpBitFieldUExtract => some .bitExtract
  | .OpBitReverse => some .bitReverse
  | .OpBitCount => some .bitCount
  | .OpLogicalOr | .OpLogicalAnd | .OpLogicalEqual | .OpLogicalNotEqual => some (.bools 2)
  | .OpLogicalNot => some (.bools 1)
  | .OpAny | .OpAll => some .anyAll
  | .OpIEqual | .OpINotEqual | .OpUGreaterThan | .OpSGreaterThan | .OpUGreaterThanEqual | .OpSGreaterThanEqual
  | .OpULessThan | .OpSLessThan | .OpULessThanEqual | .OpSLessThanEqual => some .compareInts
  | .OpFOrdEqual | .OpFUnordEqual | .OpFOrdNotEqual | .OpFUnordNotEqual | .OpFOrdLessThan | .OpFUnordLessThan
  | .OpFOrdGreaterThan | .OpFUnordGreaterThan | .OpFOrdLessThanEqual | .OpFUnordLessThanEqual
  | .OpFOrdGreaterThanEqual | .OpFUnordGreaterThanEqual => some .compareFloats
  | .OpIsNan | .OpIsInf => some .testFloat
  | .OpConvertFToU => some (.convert .float .int true false)
  | .OpConvertFToS => some (.convert .float .int false false)
  | .OpConvertSToF | .OpConvertUToF => some (.convert .int .float false false)
  | .OpUConvert => some (.convert .int .int true true)
  | .OpSConvert => some (.convert .int .int false true)
  | .OpFConvert => some (.convert .float .float false true)
  | .OpBitcast => some .bitcast
  | .OpConvertPtrToU => some .pointerToInt
  | .OpConvertUToPtr => some .intToPointer
  | .OpSelect => some .select
  | .OpUMulExtended | .OpIAddCarry | .OpISubBorrow => some (.extended true)
  | .OpSMulExtended => some (.extended false)
  | .OpDot => some .dot
  | .OpVectorTimesScalar => some .scale
  | .OpCompositeConstruct => some .construct
  | .OpCompositeExtract => some .extract
  | .OpCompositeInsert => some .insert
  | .OpVectorShuffle => some .shuffle
  | .OpVectorExtractDynamic => some .extractDynamic
  | .OpVectorInsertDynamic => some .insertDynamic
  | .OpCopyObject => some .copyObject
  | .OpCopyLogical => some .copyLogical
  | .OpLoad => some .load
  | .OpStore => some .store
  | .OpCopyMemory => some .copyMemory
  | .OpAccessChain | .OpInBoundsAccessChain => some .accessChain
  | .OpArrayLength => some .arrayLength
  | .OpVariable => some .variable
  | .OpAtomicIAdd | .OpAtomicISub | .OpAtomicSMin | .OpAtomicUMin | .OpAtomicSMax | .OpAtomicUMax | .OpAtomicAnd
  | .OpAtomicOr | .OpAtomicXor => some (.atomic .int 1)
  | .OpAtomicIIncrement | .OpAtomicIDecrement => some (.atomic .int 0)
  | .OpAtomicFAddEXT | .OpAtomicFMinEXT | .OpAtomicFMaxEXT => some (.atomic .float 1)
  | .OpAtomicLoad => some .atomicLoad
  | .OpAtomicStore => some .atomicStore
  | .OpAtomicExchange => some .atomicExchange
  | .OpAtomicCompareExchange => some .atomicCompare
  | .OpGroupNonUniformElect => some .elect
  | .OpGroupNonUniformAll | .OpGroupNonUniformAny => some .vote
  | .OpGroupNonUniformAllEqual => some .voteEqual
  | .OpGroupNonUniformBallot => some .ballot
  | .OpGroupNonUniformInverseBallot => some .inverseBallot
  | .OpGroupNonUniformBallotBitExtract => some .ballotBit
  | .OpGroupNonUniformBallotBitCount => some .ballotCount
  | .OpGroupNonUniformBallotFindLSB | .OpGroupNonUniformBallotFindMSB => some .ballotFind
  | .OpGroupNonUniformBroadcast => some .broadcast
  | .OpGroupNonUniformShuffle | .OpGroupNonUniformShuffleXor | .OpGroupNonUniformShuffleUp
  | .OpGroupNonUniformShuffleDown => some .laneShuffle
  | .OpGroupNonUniformBroadcastFirst => some .broadcastFirst
  | .OpGroupNonUniformIAdd | .OpGroupNonUniformIMul | .OpGroupNonUniformSMin | .OpGroupNonUniformSMax
  | .OpGroupNonUniformBitwiseAnd | .OpGroupNonUniformBitwiseOr | .OpGroupNonUniformBitwiseXor => some (.groupArith .int false)
  | .OpGroupNonUniformUMin | .OpGroupNonUniformUMax => some (.groupArith .int true)
  | .OpGroupNonUniformFAdd | .OpGroupNonUniformFMul | .OpGroupNonUniformFMin | .OpGroupNonUniformFMax =>
    some (.groupArith .float false)
  | .OpGroupNonUniformLogicalAnd | .OpGroupNonUniformLogicalOr | .OpGroupNonUniformLogicalXor =>
    some (.groupArith .bool false)
  | .OpControlBarrier => some .controlBarrier
  | .OpMemoryBarrier => some .memoryBarrier
  | .OpPhi => some .phi
  | .OpBranchConditional => some .branchConditional
  | .OpSwitch => some .switch
  | .OpReturn => some .return_
  | .OpReturnValue => some .returnValue
  | .OpFunctionCall => some .call
  | .OpExtInst => some .extInst
  | .OpUndef => some .undef
  | .OpBranch | .OpSelectionMerge | .OpLoopMerge | .OpUnreachable | .OpNop | .OpLine | .OpNoLine => some .none_
  | _ => none

/-- How the operands of an instruction of `GLSL.std.450` relate to the result: all have its type (`same`, of a kind and
perhaps only of 32 bits). -/
def glslRule : GlslStd450Op → Option (NumKind × Bool)
  | .Round | .RoundEven | .Trunc | .FAbs | .FSign | .Floor | .Ceil | .Fract | .Sqrt | .InverseSqrt | .FMin | .FMax
  | .FClamp | .FMix | .Step | .SmoothStep | .Fma | .NMin | .NMax | .NClamp => some (.float, false)
  | .SAbs | .SSign | .UMin | .SMin | .UMax | .SMax | .UClamp | .SClamp => some (.int, false)
  | .FindILsb | .FindSMsb | .FindUMsb => some (.int, true)
  | _ => none

section
variable (Γ : TypeEnv) (ret rt : Id)

/-- The result is a scalar or vector `r` with `P r`. -/
def Res (P : Num → Prop) : Prop := Holds (Γ.num? rt) P
instance (P : Num → Prop) [DecidablePred P] : Decidable (Res Γ rt P) := by unfold Res; infer_instance

/-- Lengths of the vectors among the constituents of a vector with components of type `e`, 1 for a component. -/
def parts? (e : Id) (xs : List Id) : Option (List Nat) := xs.mapM fun x =>
  (Γ.typeOf[x]?).bind fun t => if t = e then some 1 else match Γ.types[t]? with
    | some (.vector f n) => if f = e then some n else none
    | _ => none

/-- `xs` are the constituents of a composite of type `rt`. Constants have one constituent for each component. -/
def Constituents (constant : Bool) (xs : List Id) : Prop := Holds Γ.types[rt]? fun
  | .vector e n => Holds (parts? Γ e xs) fun ns => ns.sum = n ∧ 2 ≤ ns.length ∧ (constant = true → ns.length = n)
  | .array e (some n) => xs.length = n ∧ ∀ x ∈ xs, HasType Γ x e
  | .struct ms => xs.map (Γ.typeOf[·]?) = ms.map some
  | _ => False

instance (c : Bool) (xs : List Id) : Decidable (Constituents Γ rt c xs) := by
  unfold Constituents
  decide_cases

/-- **What a rule asks** of the operands `ws` after the result type `rt` and the result, in a function that returns
`ret`. -/
def Rule.Holds : Rule → List UInt32 → Prop
  | .ints k, xs => xs.length = k ∧ Res Γ rt fun r => r.kind = .int ∧ ∀ x ∈ xs, Binary.Holds (Γ.valueNum? x) fun a =>
      a.kind = .int ∧ a.width = r.width ∧ a.SameDim r
  | .unsigned2, [a, b] => Res Γ rt (fun r => r.kind = .int ∧ r.signed = false) ∧ HasType Γ a rt ∧ HasType Γ b rt
  | .floats k, xs => xs.length = k ∧ Res Γ rt (·.kind = .float) ∧ ∀ x ∈ xs, HasType Γ x rt
  | .shift, [a, s] => Res Γ rt fun r => r.kind = .int ∧
      (Binary.Holds (Γ.valueNum? a) fun a => a.kind = .int ∧ a.width = r.width ∧ a.SameDim r) ∧
      Binary.Holds (Γ.valueNum? s) fun s => s.kind = .int ∧ s.SameDim r
  | .bitInsert, [a, b, o, n] => Res Γ rt (fun r => r.kind = .int ∧ r.width = 32) ∧ HasType Γ a rt ∧ HasType Γ b rt ∧
      IsInt Γ o ∧ IsInt Γ n
  | .bitExtract, [a, o, n] => Res Γ rt (fun r => r.kind = .int ∧ r.width = 32) ∧ HasType Γ a rt ∧ IsInt Γ o ∧ IsInt Γ n
  | .bitReverse, [a] => Res Γ rt (fun r => r.kind = .int ∧ r.width = 32) ∧ HasType Γ a rt
  | .bitCount, [a] => Res Γ rt fun r => r.kind = .int ∧
      Binary.Holds (Γ.valueNum? a) fun a => a.kind = .int ∧ a.width = 32 ∧ a.SameDim r
  | .bools k, xs => xs.length = k ∧ Res Γ rt (·.kind = .bool) ∧ ∀ x ∈ xs, HasType Γ x rt
  | .anyAll, [a] => Res Γ rt (· = { kind := .bool }) ∧ Binary.Holds (Γ.valueNum? a) fun a => a.kind = .bool ∧ a.isVec = true
  | .compareInts, [a, b] => Res Γ rt fun r => r.kind = .bool ∧ Binary.Holds (Γ.valueNum? a) fun a =>
      a.kind = .int ∧ a.SameDim r ∧ Binary.Holds (Γ.valueNum? b) fun b => b.kind = .int ∧ b.width = a.width ∧ b.SameDim r
  | .compareFloats, [a, b] => Res Γ rt fun r => r.kind = .bool ∧ Γ.typeOf[a]? = Γ.typeOf[b]? ∧
      Binary.Holds (Γ.valueNum? a) fun a => a.kind = .float ∧ a.SameDim r
  | .testFloat, [a] => Res Γ rt fun r => r.kind = .bool ∧ Binary.Holds (Γ.valueNum? a) fun a => a.kind = .float ∧ a.SameDim r
  | .convert s t u d, [a] => Res Γ rt fun r => r.kind = t ∧ (u = true → r.signed = false) ∧
      Binary.Holds (Γ.valueNum? a) fun a => a.kind = s ∧ a.SameDim r ∧ (d = true → a.width ≠ r.width)
  | .bitcast, [a] => Binary.Holds (bitSize? Γ rt) fun n => (Γ.typeOf[a]?).bind (bitSize? Γ) = some n
  | .pointerToInt, [a] => Res Γ rt (fun r => r.kind = .int ∧ r.signed = false ∧ r.isVec = false) ∧
      PointsTo Γ a fun sc _ => sc = .physicalStorageBuffer
  | .intToPointer, [a] => IsInt Γ a ∧ Binary.Holds Γ.types[rt]? fun
      | .pointer sc _ => sc = .physicalStorageBuffer
      | _ => False
  | .select, [c, a, b] => HasType Γ a rt ∧ HasType Γ b rt ∧ Binary.Holds (Γ.valueNum? c) fun c => c.kind = .bool ∧
      (c.isVec = true → Res Γ rt fun r => c.SameDim r) ∧ Γ.types[rt]? ≠ some .void
  | .extended u, [a, b] => HasType Γ b ((Γ.typeOf[a]?).getD 0) ∧ Binary.Holds Γ.types[rt]? fun
      | .struct ms => ms = [(Γ.typeOf[a]?).getD 0, (Γ.typeOf[a]?).getD 0] ∧
          Binary.Holds (Γ.valueNum? a) fun a => a.kind = .int ∧ (u = true → a.signed = false)
      | _ => False
  | .dot, [a, b] => Γ.typeOf[a]? = Γ.typeOf[b]? ∧ Binary.Holds (Γ.declOf? a) fun
      | .vector e _ => e = rt ∧ Res Γ rt (·.kind = .float)
      | _ => False
  | .scale, [a, s] => HasType Γ a rt ∧ Binary.Holds Γ.types[rt]? fun
      | .vector e _ => HasType Γ s e ∧ Res Γ rt (·.kind = .float)
      | _ => False
  | .construct, xs => Constituents Γ rt false xs
  | .extract, a :: is => is ≠ [] ∧ (Γ.typeOf[a]?).bind (Γ.literalWalk? · is) = some rt
  | .insert, a :: c :: is => HasType Γ c rt ∧ is ≠ [] ∧ Binary.Holds (Γ.literalWalk? rt is) (HasType Γ a)
  | .shuffle, a :: b :: ks => Binary.Holds Γ.types[rt]? fun
      | .vector e n => ks.length = n ∧ Binary.Holds (parts? Γ e [a, b]) fun ns =>
          (∀ x ∈ [a, b], ¬ HasType Γ x e) ∧ ∀ k ∈ ks, k = 0xffffffff ∨ k.toNat < ns.sum
      | _ => False
  | .extractDynamic, [a, i] => IsInt Γ i ∧ Binary.Holds (Γ.declOf? a) fun
      | .vector e _ => e = rt
      | _ => False
  | .insertDynamic, [a, x, i] => HasType Γ a rt ∧ IsInt Γ i ∧ Binary.Holds Γ.types[rt]? fun
      | .vector e _ => HasType Γ x e
      | _ => False
  | .copyObject, [a] => HasType Γ a rt ∧ Γ.types[rt]? ≠ some .void
  | .copyLogical, [a] => ¬ HasType Γ a rt ∧ Binary.Holds Γ.typeOf[a]? fun t => Γ.matching 32 t rt = true
  | .load, p :: ops => PointsTo Γ p fun sc q => q = rt ∧ MemoryOperands Γ false (sc == .physicalStorageBuffer) ops
  | .store, p :: x :: ops => PointsTo Γ p fun sc q => HasType Γ x q ∧ readOnly sc = false ∧
      MemoryOperands Γ true (sc == .physicalStorageBuffer) ops
  | .copyMemory, p :: q :: ops => (PointsTo Γ p fun sc t => readOnly sc = false ∧ sc ≠ .physicalStorageBuffer ∧
      PointsTo Γ q fun sc' t' => t' = t ∧ sc' ≠ .physicalStorageBuffer) ∧
      if (splitMemoryOperands ops).2 = [] then CopyOperands Γ ops
      else MemoryOperands Γ true false (splitMemoryOperands ops).1 ∧ MemoryOperands Γ false false (splitMemoryOperands ops).2
  | .accessChain, p :: is => PointsTo Γ p fun sc q => (∀ i ∈ is, IsInt Γ i) ∧ Binary.Holds (Γ.walk? q is) fun t =>
      Γ.types[rt]? = some (.pointer sc t)
  | .arrayLength, [p, m] => Res Γ rt (· = { kind := .int, width := 32 }) ∧ PointsTo Γ p fun _ q => Binary.Holds Γ.types[q]? fun
      | .struct ms => ms.length = m.toNat + 1 ∧ Binary.Holds (ms[m.toNat]?.bind (Γ.types[·]?)) fun
          | .runtimeArray _ => True
          | _ => False
      | _ => False
  | .variable, sc :: init => Binary.Holds Γ.types[rt]? fun
      | .pointer sc' q => sc' = .ofWord sc ∧ Γ.types[q]? ≠ some .void ∧
          ∀ x ∈ init, HasType Γ x q ∧ Γ.consts.contains x = true
      | _ => False
  | .atomic k n, p :: s :: m :: xs => AtomicTarget Γ p rt k ∧ SyncMemoryScope Γ s ∧ Semantics Γ m 0 ∧ xs.length = n ∧
      ∀ x ∈ xs, HasType Γ x rt
  | .atomicLoad, [p, s, m] => (AtomicTarget Γ p rt .int ∨ AtomicTarget Γ p rt .float) ∧ SyncMemoryScope Γ s ∧ Semantics Γ m 0xc
  | .atomicStore, [p, s, m, x] => Binary.Holds Γ.typeOf[x]? (fun t => AtomicTarget Γ p t .int ∨ AtomicTarget Γ p t .float) ∧
      SyncMemoryScope Γ s ∧ Semantics Γ m 0xa
  | .atomicExchange, [p, s, m, x] => (AtomicTarget Γ p rt .int ∨ AtomicTarget Γ p rt .float) ∧ SyncMemoryScope Γ s ∧
      Semantics Γ m 0 ∧ HasType Γ x rt
  | .atomicCompare, [p, s, m, m', x, c] => AtomicTarget Γ p rt .int ∧ SyncMemoryScope Γ s ∧ Semantics Γ m 0 ∧
      Semantics Γ m' 0xc ∧ HasType Γ x rt ∧ HasType Γ c rt
  | .elect, [s] => IsConst Γ s (· = 3) ∧ Res Γ rt (· = { kind := .bool })
  | .vote, [s, a] => IsConst Γ s (· = 3) ∧ Res Γ rt (· = { kind := .bool }) ∧ IsBool Γ a
  | .voteEqual, [s, a] => IsConst Γ s (· = 3) ∧ Res Γ rt (· = { kind := .bool }) ∧ (Γ.valueNum? a).isSome = true
  | .ballot, [s, a] => IsConst Γ s (· = 3) ∧ IsBool Γ a ∧
      Res Γ rt (· = { kind := .int, width := 32, isVec := true, count := 4 })
  | .inverseBallot, [s, a] => IsConst Γ s (· = 3) ∧ Res Γ rt (· = { kind := .bool }) ∧ IsBallot Γ a
  | .ballotBit, [s, a, i] => IsConst Γ s (· = 3) ∧ Res Γ rt (· = { kind := .bool }) ∧ IsBallot Γ a ∧ IsUInt32 Γ i
  | .ballotCount, [s, g, a] => IsConst Γ s (· = 3) ∧ g ≤ 2 ∧ IsBallot Γ a ∧
      Res Γ rt (· = { kind := .int, width := 32 })
  | .ballotFind, [s, a] => IsConst Γ s (· = 3) ∧ IsBallot Γ a ∧ Res Γ rt (· = { kind := .int, width := 32 })
  | .broadcast, [s, a, i] => IsConst Γ s (· = 3) ∧ HasType Γ a rt ∧ (Γ.num? rt).isSome = true ∧
      Binary.Holds (Γ.valueNum? i) fun i => i.kind = .int ∧ i.signed = false ∧ i.isVec = false
  | .laneShuffle, [s, a, i] => IsConst Γ s (· = 3) ∧ HasType Γ a rt ∧ (Γ.num? rt).isSome = true ∧ IsUInt32 Γ i
  | .broadcastFirst, [s, a] => IsConst Γ s (· = 3) ∧ HasType Γ a rt ∧ (Γ.num? rt).isSome = true
  | .groupArith k u, s :: g :: a :: cluster => IsConst Γ s (· = 3) ∧ HasType Γ a rt ∧
      Res Γ rt (fun r => r.kind = k ∧ (u = true → r.signed = false)) ∧
      (g ≤ 2 ∧ cluster = [] ∨ g = 3 ∧ cluster.length = 1 ∧ ∀ c ∈ cluster, IsConst Γ c fun n => n ≠ 0 ∧ n &&& (n - 1) = 0)
  | .controlBarrier, [e, s, m] => IsConst Γ e (· ∈ [2, 3]) ∧ SyncMemoryScope Γ s ∧ BarrierSemantics Γ m true
  | .memoryBarrier, [s, m] => SyncMemoryScope Γ s ∧ BarrierSemantics Γ m false
  | .phi, xs => Γ.types[rt]? ≠ some .void ∧ go xs
  | .branchConditional, c :: _ => IsBool Γ c
  | .switch, s :: _ => IsInt Γ s
  | .return_, [] => Γ.types[ret]? = some .void
  | .returnValue, [x] => HasType Γ x ret ∧ Γ.types[ret]? ≠ some .void
  | .call, f :: xs => Binary.Holds ((Γ.fnTypes[f]?).bind (Γ.types[·]?)) fun
      | .function r ps => r = rt ∧ xs.map (Γ.typeOf[·]?) = ps.map some
      | _ => False
  | .extInst, set :: o :: xs => Binary.Holds Γ.extSets[set]? fun name =>
      (name = "GLSL.std.450" ∧ Binary.Holds (GlslStd450Op.ofWord? o) fun g => g.operands.length = xs.length ∧
        Binary.Holds (glslRule g) fun k => Res Γ rt fun r => r.kind = k.1 ∧ (k.2 = true → r.width = 32) ∧
          ∀ x ∈ xs, Binary.Holds (Γ.valueNum? x) fun a => a.kind = k.1 ∧ a.width = r.width ∧ a.SameDim r) ∨
      name.startsWith "NonSemantic." = true
  | .undef, [] => Binary.Holds Γ.types[rt]? (· ≠ .void)
  | .none_, _ => True
  | _, _ => False
where
  /-- The variables of an `OpPhi`; its parents are the business of the control-flow rules. -/
  go : List UInt32 → Prop
    | [] => True
    | x :: _ :: rest => HasType Γ x rt ∧ go rest
    | [_] => False

instance decGo : ∀ xs, Decidable (Rule.Holds.go Γ rt xs)
  | [] => .isTrue trivial
  | [_] => .isFalse id
  | _ :: _ :: rest => by unfold Rule.Holds.go; exact @instDecidableAnd _ _ _ (decGo rest)

/-! One decision procedure for each rule. A single one for all would have every rule in its type, and the kernel would copy them
all for each instruction. -/

/-- Decide `r.Holds` for a given rule: look at the operands until the rule applies. -/
macro "decide_rule" : tactic => `(tactic| (
  intro ws
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, ws⟩⟩⟩⟩⟩⟩⟩ <;> dsimp only [Rule.Holds] <;> decide_cases))

def Rule.dec_ints (arity : Nat) : ∀ ws, Decidable ((Rule.ints arity).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_unsigned2 : ∀ ws, Decidable ((Rule.unsigned2).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_floats (arity : Nat) : ∀ ws, Decidable ((Rule.floats arity).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_shift : ∀ ws, Decidable ((Rule.shift).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_bitInsert : ∀ ws, Decidable ((Rule.bitInsert).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_bitExtract : ∀ ws, Decidable ((Rule.bitExtract).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_bitReverse : ∀ ws, Decidable ((Rule.bitReverse).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_bitCount : ∀ ws, Decidable ((Rule.bitCount).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_bools (arity : Nat) : ∀ ws, Decidable ((Rule.bools arity).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_anyAll : ∀ ws, Decidable ((Rule.anyAll).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_compareInts : ∀ ws, Decidable ((Rule.compareInts).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_compareFloats : ∀ ws, Decidable ((Rule.compareFloats).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_testFloat : ∀ ws, Decidable ((Rule.testFloat).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_convert (source target : NumKind) (u differ : Bool) : ∀ ws, Decidable ((Rule.convert source target u differ).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_bitcast : ∀ ws, Decidable ((Rule.bitcast).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_pointerToInt : ∀ ws, Decidable ((Rule.pointerToInt).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_intToPointer : ∀ ws, Decidable ((Rule.intToPointer).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_select : ∀ ws, Decidable ((Rule.select).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_extended (unsignedOnly : Bool) : ∀ ws, Decidable ((Rule.extended unsignedOnly).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_dot : ∀ ws, Decidable ((Rule.dot).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_scale : ∀ ws, Decidable ((Rule.scale).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_construct : ∀ ws, Decidable ((Rule.construct).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_extract : ∀ ws, Decidable ((Rule.extract).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_insert : ∀ ws, Decidable ((Rule.insert).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_shuffle : ∀ ws, Decidable ((Rule.shuffle).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_extractDynamic : ∀ ws, Decidable ((Rule.extractDynamic).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_insertDynamic : ∀ ws, Decidable ((Rule.insertDynamic).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_copyObject : ∀ ws, Decidable ((Rule.copyObject).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_copyLogical : ∀ ws, Decidable ((Rule.copyLogical).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_load : ∀ ws, Decidable ((Rule.load).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_store : ∀ ws, Decidable ((Rule.store).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_copyMemory : ∀ ws, Decidable ((Rule.copyMemory).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_accessChain : ∀ ws, Decidable ((Rule.accessChain).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_arrayLength : ∀ ws, Decidable ((Rule.arrayLength).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_variable : ∀ ws, Decidable ((Rule.variable).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_atomic (kind : NumKind) (values : Nat) : ∀ ws, Decidable ((Rule.atomic kind values).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_atomicLoad : ∀ ws, Decidable ((Rule.atomicLoad).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_atomicStore : ∀ ws, Decidable ((Rule.atomicStore).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_atomicExchange : ∀ ws, Decidable ((Rule.atomicExchange).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_atomicCompare : ∀ ws, Decidable ((Rule.atomicCompare).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_elect : ∀ ws, Decidable ((Rule.elect).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_vote : ∀ ws, Decidable ((Rule.vote).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_voteEqual : ∀ ws, Decidable ((Rule.voteEqual).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_ballot : ∀ ws, Decidable ((Rule.ballot).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_inverseBallot : ∀ ws, Decidable ((Rule.inverseBallot).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_ballotBit : ∀ ws, Decidable ((Rule.ballotBit).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_ballotCount : ∀ ws, Decidable ((Rule.ballotCount).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_ballotFind : ∀ ws, Decidable ((Rule.ballotFind).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_broadcast : ∀ ws, Decidable ((Rule.broadcast).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_laneShuffle : ∀ ws, Decidable ((Rule.laneShuffle).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_broadcastFirst : ∀ ws, Decidable ((Rule.broadcastFirst).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_groupArith (kind : NumKind) (unsignedOnly : Bool) : ∀ ws, Decidable ((Rule.groupArith kind unsignedOnly).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_controlBarrier : ∀ ws, Decidable ((Rule.controlBarrier).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_memoryBarrier : ∀ ws, Decidable ((Rule.memoryBarrier).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_phi : ∀ ws, Decidable ((Rule.phi).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_branchConditional : ∀ ws, Decidable ((Rule.branchConditional).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_switch : ∀ ws, Decidable ((Rule.switch).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_return_ : ∀ ws, Decidable ((Rule.return_).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_returnValue : ∀ ws, Decidable ((Rule.returnValue).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_call : ∀ ws, Decidable ((Rule.call).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_extInst : ∀ ws, Decidable ((Rule.extInst).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_undef : ∀ ws, Decidable ((Rule.undef).Holds Γ ret rt ws) := by decide_rule
def Rule.dec_none_ : ∀ ws, Decidable ((Rule.none_).Holds Γ ret rt ws) := by decide_rule

instance decRule : ∀ (r : Rule) (ws : List UInt32), Decidable (r.Holds Γ ret rt ws)
  | .ints arity => Rule.dec_ints Γ ret rt arity
  | .unsigned2 => Rule.dec_unsigned2 Γ ret rt
  | .floats arity => Rule.dec_floats Γ ret rt arity
  | .shift => Rule.dec_shift Γ ret rt
  | .bitInsert => Rule.dec_bitInsert Γ ret rt
  | .bitExtract => Rule.dec_bitExtract Γ ret rt
  | .bitReverse => Rule.dec_bitReverse Γ ret rt
  | .bitCount => Rule.dec_bitCount Γ ret rt
  | .bools arity => Rule.dec_bools Γ ret rt arity
  | .anyAll => Rule.dec_anyAll Γ ret rt
  | .compareInts => Rule.dec_compareInts Γ ret rt
  | .compareFloats => Rule.dec_compareFloats Γ ret rt
  | .testFloat => Rule.dec_testFloat Γ ret rt
  | .convert source target u differ => Rule.dec_convert Γ ret rt source target u differ
  | .bitcast => Rule.dec_bitcast Γ ret rt
  | .pointerToInt => Rule.dec_pointerToInt Γ ret rt
  | .intToPointer => Rule.dec_intToPointer Γ ret rt
  | .select => Rule.dec_select Γ ret rt
  | .extended unsignedOnly => Rule.dec_extended Γ ret rt unsignedOnly
  | .dot => Rule.dec_dot Γ ret rt
  | .scale => Rule.dec_scale Γ ret rt
  | .construct => Rule.dec_construct Γ ret rt
  | .extract => Rule.dec_extract Γ ret rt
  | .insert => Rule.dec_insert Γ ret rt
  | .shuffle => Rule.dec_shuffle Γ ret rt
  | .extractDynamic => Rule.dec_extractDynamic Γ ret rt
  | .insertDynamic => Rule.dec_insertDynamic Γ ret rt
  | .copyObject => Rule.dec_copyObject Γ ret rt
  | .copyLogical => Rule.dec_copyLogical Γ ret rt
  | .load => Rule.dec_load Γ ret rt
  | .store => Rule.dec_store Γ ret rt
  | .copyMemory => Rule.dec_copyMemory Γ ret rt
  | .accessChain => Rule.dec_accessChain Γ ret rt
  | .arrayLength => Rule.dec_arrayLength Γ ret rt
  | .variable => Rule.dec_variable Γ ret rt
  | .atomic kind values => Rule.dec_atomic Γ ret rt kind values
  | .atomicLoad => Rule.dec_atomicLoad Γ ret rt
  | .atomicStore => Rule.dec_atomicStore Γ ret rt
  | .atomicExchange => Rule.dec_atomicExchange Γ ret rt
  | .atomicCompare => Rule.dec_atomicCompare Γ ret rt
  | .elect => Rule.dec_elect Γ ret rt
  | .vote => Rule.dec_vote Γ ret rt
  | .voteEqual => Rule.dec_voteEqual Γ ret rt
  | .ballot => Rule.dec_ballot Γ ret rt
  | .inverseBallot => Rule.dec_inverseBallot Γ ret rt
  | .ballotBit => Rule.dec_ballotBit Γ ret rt
  | .ballotCount => Rule.dec_ballotCount Γ ret rt
  | .ballotFind => Rule.dec_ballotFind Γ ret rt
  | .broadcast => Rule.dec_broadcast Γ ret rt
  | .laneShuffle => Rule.dec_laneShuffle Γ ret rt
  | .broadcastFirst => Rule.dec_broadcastFirst Γ ret rt
  | .groupArith kind unsignedOnly => Rule.dec_groupArith Γ ret rt kind unsignedOnly
  | .controlBarrier => Rule.dec_controlBarrier Γ ret rt
  | .memoryBarrier => Rule.dec_memoryBarrier Γ ret rt
  | .phi => Rule.dec_phi Γ ret rt
  | .branchConditional => Rule.dec_branchConditional Γ ret rt
  | .switch => Rule.dec_switch Γ ret rt
  | .return_ => Rule.dec_return_ Γ ret rt
  | .returnValue => Rule.dec_returnValue Γ ret rt
  | .call => Rule.dec_call Γ ret rt
  | .extInst => Rule.dec_extInst Γ ret rt
  | .undef => Rule.dec_undef Γ ret rt
  | .none_ => Rule.dec_none_ Γ ret rt

end

end LeanSpv.Binary
