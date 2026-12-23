import LeanSpv.Lift.Types
import LeanSpv.Simt.AluUb
import LeanSpv.Core.IdMap

/-!
# Decorations, constants and the module table (`LeanSpv.Lift.Decorations`)

`DecoTable.build` indexes the annotations; `ModuleTable.build` then resolves the global section in order:
types with their layouts, constants with their values, and module-scope variables with their descriptors.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Simt

inductive LiftError where
  /-- A construct outside the integer compute subset. -/
  | unsupported (what : String)
  | malformed (what : String)
  deriving DecidableEq, Repr, Inhabited

instance : ToString LiftError where
  toString
    | .unsupported w => s!"unsupported: {w}"
    | .malformed w => s!"malformed: {w}"

abbrev M := Except LiftError

def need {α : Type} (what : String) : Option α → M α
  | some a => .ok a
  | none => .error (.malformed what)

/-! ## Decorations -/

/-- The built-in variables of the compute stage. -/
inductive BuiltInVar where
  | numWorkgroups | workgroupSize | workgroupId | localInvocationId | globalInvocationId
  | localInvocationIndex | subgroupSize | numSubgroups | subgroupId | subgroupLocalInvocationId
  deriving DecidableEq, Repr, Inhabited

def BuiltInVar.ofBuiltIn : BuiltIn → Option BuiltInVar
  | .NumWorkgroups => some .numWorkgroups
  | .WorkgroupSize => some .workgroupSize
  | .WorkgroupId => some .workgroupId
  | .LocalInvocationId => some .localInvocationId
  | .GlobalInvocationId => some .globalInvocationId
  | .LocalInvocationIndex => some .localInvocationIndex
  | .SubgroupSize => some .subgroupSize
  | .NumSubgroups => some .numSubgroups
  | .SubgroupId => some .subgroupId
  | .SubgroupLocalInvocationId => some .subgroupLocalInvocationId
  | _ => none

/-- The decorations of one target (an id, or a member of a structure type). -/
structure Deco where
  set         : Option Nat := none
  binding     : Option Nat := none
  builtIn     : Option BuiltIn := none
  arrayStride : Option Nat := none
  offset      : Option Nat := none
  specId      : Option Nat := none
  block       : Bool := false
  bufferBlock : Bool := false
  coherent    : Bool := false
  volatile    : Bool := false
  nonWritable : Bool := false
  nonReadable : Bool := false
  deriving Repr, Inhabited

/-- Add the decoration in `ws`: the decoration and its literals. -/
def Deco.add (d : Deco) : List UInt32 → Deco
  | [] => d
  | w :: ws =>
    let arg := ws.head?.map (·.toNat)
    match Decoration.ofWord? w with
    | some .DescriptorSet => { d with set := arg }
    | some .Binding => { d with binding := arg }
    | some .BuiltIn => { d with builtIn := ws.head?.bind BuiltIn.ofWord? }
    | some .ArrayStride => { d with arrayStride := arg }
    | some .Offset => { d with offset := arg }
    | some .SpecId => { d with specId := arg }
    | some .Block => { d with block := true }
    | some .BufferBlock => { d with bufferBlock := true }
    | some .Coherent => { d with coherent := true }
    | some .Volatile => { d with volatile := true }
    | some .NonWritable => { d with nonWritable := true }
    | some .NonReadable => { d with nonReadable := true }
    | _ => d

structure DecoTable where
  ids     : IdMap Deco := {}
  /-- Per structure type, the decorated members. -/
  members : IdMap (List (Nat × Deco)) := {}

namespace DecoTable

def id (t : DecoTable) (i : Id) : Deco := t.ids.getD i {}
def member (t : DecoTable) (i : Id) (k : Nat) : Deco := ((t.members.getD i []).lookup k).getD {}

def step (t : DecoTable) (i : Inst) : M DecoTable :=
  match i.op, i.raw.operands.toList with
  | .OpDecorate, x :: ws => .ok { t with ids := t.ids.insert x ((t.id x).add ws) }
  | .OpMemberDecorate, x :: k :: ws =>
    let ms := (k.toNat, (t.member x k.toNat).add ws) :: t.members.getD x []
    .ok { t with members := t.members.insert x ms }
  | .OpDecorateString, _ | .OpMemberDecorateString, _ => .ok t
  | o, _ => .error (.unsupported s!"{o}")

def build (v : ModuleView) : M DecoTable := v.annotations.foldlM step {}

end DecoTable

/-! ## Constants and variables -/

/-- A module-scope variable. -/
structure GlobalVar where
  id   : Id
  sc   : StorageClass
  ty   : Ty
  deco : Deco
  init : Option Id := none
  /-- Some member of the block is `Coherent`. -/
  coherentBlock : Bool := false
  deriving Repr, Inhabited

structure ModuleTable where
  decos  : DecoTable := {}
  types  : IdMap Ty := {}
  /-- Structure types with a `Coherent` member. -/
  coherentTypes : IdSet := {}
  /-- Value of each constant, as a register holds it. -/
  consts : IdMap Value := {}
  constList : Array (Id × Value) := #[]
  /-- Type of each typed global. -/
  typeOf : IdMap Ty := {}
  vars   : Array GlobalVar := #[]
  /-- Imported extended instruction sets. -/
  extSets : IdMap String := {}
  /-- Global undefined values. -/
  undefs : Array Id := #[]
  /-- The constant decorated `BuiltIn WorkgroupSize`. -/
  wgSizeConst : Option Id := none

namespace ModuleTable

def ty (t : ModuleTable) (i : Id) : M Ty := need s!"id {i} is not a type" t.types[i]?

def constNat? (t : ModuleTable) (i : Id) : Option Nat := match t.consts[i]? with
  | some (.scalar (.u32 v)) => some v.toNat
  | some (.scalar (.u64 v)) => some v.toNat
  | _ => none

def constNat (t : ModuleTable) (i : Id) : M Nat := need s!"id {i} is not an integer constant" (t.constNat? i)

def scope (t : ModuleTable) (i : Id) : M Scope := do
  need s!"id {i} is not a scope" (Scope.ofWord? (.ofNat (← t.constNat i)))

/-- Memory semantics as they act: without an ordering, the storage classes in the mask have no effect ("Relaxed", the
mask `UniformMemory` of a GLSL atomic without `gl_Semantics…`). -/
def sem (t : ModuleTable) (i : Id) : M MemSemMask := return effective ⟨.ofNat (← t.constNat i)⟩
where
  effective (m : MemSemMask) : MemSemMask := if m.hasAcq || m.hasRel then m else .none

/-- A register value from its leaves. -/
def ofScalars (ty : Ty) (xs : List Scalar) : Value := match ty.scalar?, xs with
  | some _, [x] => .scalar x
  | _, _ => .comp xs

def zeroOf : Leaf → Scalar
  | .bool => .bool false
  | .i32 => .u32 0
  | .i64 => .u64 0

def literal (ty : Ty) (ws : List UInt32) : M Value := match ty, ws with
  | .int 32 _, w :: _ => .ok (.scalar (.u32 w.toBitVec))
  | .int 64 _, lo :: hi :: _ => .ok (.scalar (.u64 (hi.toBitVec ++ lo.toBitVec)))
  | _, _ => .error (.unsupported s!"constant of type {ty}")

/-- Binary instructions by opcode; the operand order is that of SPIR-V. -/
def binOp? : Opcode → Option BinOp
  | .OpIAdd => some .iAdd | .OpISub => some .iSub | .OpIMul => some .iMul
  | .OpUDiv => some .uDiv | .OpUMod => some .uMod
  | .OpSDiv => some .sDiv | .OpSRem => some .sRem | .OpSMod => some .sMod
  | .OpShiftLeftLogical => some .shiftLeftLogical
  | .OpShiftRightLogical => some .shiftRightLogical
  | .OpShiftRightArithmetic => some .shiftRightArithmetic
  | .OpBitwiseAnd => some .bitwiseAnd | .OpBitwiseOr => some .bitwiseOr
  | .OpBitwiseXor => some .bitwiseXor
  | .OpIEqual => some .iEqual | .OpINotEqual => some .iNotEqual
  | .OpULessThan => some .uLessThan | .OpULessThanEqual => some .uLessThanEqual
  | .OpUGreaterThan => some .uGreaterThan | .OpUGreaterThanEqual => some .uGreaterThanEqual
  | .OpSLessThan => some .sLessThan | .OpSLessThanEqual => some .sLessThanEqual
  | .OpSGreaterThan => some .sGreaterThan | .OpSGreaterThanEqual => some .sGreaterThanEqual
  | .OpLogicalAnd => some .logicalAnd | .OpLogicalOr => some .logicalOr
  | .OpLogicalEqual => some .logicalEqual | .OpLogicalNotEqual => some .logicalNotEqual
  | _ => none

/-- Unary instructions by opcode, given the width of the result. -/
def unOp? (result : Ty) : Opcode → Option UnOp
  | .OpSNegate => some .sNegate
  | .OpNot => some .not
  | .OpLogicalNot => some .logicalNot
  | .OpBitCount => some .bitCount
  | .OpBitReverse => some .bitReverse
  | .OpUConvert => (width result).map .uConvert
  | .OpSConvert => (width result).map .sConvert
  | _ => none
where
  width (t : Ty) : Option ElemTy := match t.component with
    | .int 32 _ => some .u32
    | .int 64 _ => some .u64
    | _ => none

def resValue (what : String) : Res Value → M Value
  | .ok v => .ok v
  | .ub r => .error (.malformed s!"{what}: {repr r}")

/-- `OpSpecConstantOp`. -/
def specOp (t : ModuleTable) (result : Ty) (o : Opcode) (args : List UInt32) : M Value := do
  let val (i : Id) := need s!"id {i} is not a constant" t.consts[i]?
  match binOp? o, unOp? result o, o, args with
  | some op, _, _, [a, b] => resValue s!"{o}" (Value.bin op (← val a) (← val b))
  | _, some op, _, [a] => resValue s!"{o}" (Value.un op (← val a))
  | _, _, .OpSelect, [c, a, b] =>
    match ← val c with
    | .scalar (.bool c) => val (if c then a else b)
    | _ => .error (.unsupported "OpSelect of vectors in a constant")
  | _, _, .OpBitcast, [a] => val a
  | _, _, _, _ => .error (.unsupported s!"OpSpecConstantOp {o}")

/-- Overrides for specialization constants, by `SpecId`. -/
abbrev SpecMap := List (Nat × UInt64)

def addConst (t : ModuleTable) (id : Id) (ty : Ty) (v : Value) : ModuleTable :=
  { t with consts := t.consts.insert id v, constList := t.constList.push (id, v),
           typeOf := t.typeOf.insert id ty }

/-- The packed layout of a structure type that has no `Offset`s. -/
def packed (ts : List Ty) : List (Nat × Ty) :=
  (ts.foldl (fun (acc, o) t => ((o, t) :: acc, o + t.size)) (([] : List (Nat × Ty)), 0)).1.reverse

def fnStep (spec : SpecMap) (t : ModuleTable) (i : Inst) : M ModuleTable := do
  let ws := i.raw.operands.toList
  let setTy (id : Id) (ty : Ty) : M ModuleTable := .ok { t with types := t.types.insert id ty }
  let stride (id : Id) (e : Ty) := ((t.decos.id id).arrayStride).getD e.size
  match i.op, ws with
  | .OpTypeVoid, id :: _ => setTy id .void
  | .OpTypeBool, id :: _ => setTy id .bool
  | .OpTypeInt, id :: w :: s :: _ => setTy id (.int w.toNat (s != 0))
  | .OpTypeVector, id :: e :: n :: _ => setTy id (.vec n.toNat (← t.ty e))
  | .OpTypeArray, id :: e :: n :: _ =>
    let e ← t.ty e
    setTy id (.array e (← t.constNat n) (stride id e))
  | .OpTypeRuntimeArray, id :: e :: _ =>
    let e ← t.ty e
    setTy id (.runtimeArray e (stride id e))
  | .OpTypeStruct, id :: ms =>
    let ts ← ms.mapM t.ty
    let offs := (List.range ms.length).map fun k => (t.decos.member id k).offset
    let fields := if offs.all (·.isSome) then (offs.map (·.getD 0)).zip ts else packed ts
    let coh := (List.range ms.length).any fun k => (t.decos.member id k).coherent
    let t := if coh then { t with coherentTypes := t.coherentTypes.add id } else t
    .ok { t with types := t.types.insert id (.struct (.ofList fields)) }
  | .OpTypePointer, id :: sc :: p :: _ =>
    let t := if t.coherentTypes.contains p then
      { t with coherentTypes := t.coherentTypes.add id } else t
    .ok { t with types := t.types.insert id (.ptr (.ofWord sc) (← t.ty p)) }
  | .OpTypeFunction, id :: r :: ps =>
    setTy id (.func (← t.ty r) (.ofList ((← ps.mapM t.ty).map ((0, ·)))))
  | .OpConstantTrue, ty :: id :: _ | .OpSpecConstantTrue, ty :: id :: _
  | .OpConstantFalse, ty :: id :: _ | .OpSpecConstantFalse, ty :: id :: _ =>
    let dflt := i.op == .OpConstantTrue || i.op == .OpSpecConstantTrue
    let b := match (t.decos.id id).specId.bind (spec.lookup ·) with
      | some v => if i.op == .OpSpecConstantTrue || i.op == .OpSpecConstantFalse then v != 0 else dflt
      | none => dflt
    .ok (t.addConst id (← t.ty ty) (.scalar (.bool b)))
  | .OpConstant, ty :: id :: ls =>
    let ty ← t.ty ty
    .ok (t.addConst id ty (← literal ty ls))
  | .OpSpecConstant, ty :: id :: ls =>
    let ty ← t.ty ty
    let ls := match (t.decos.id id).specId.bind (spec.lookup ·) with
      | some v => [v.toUInt32, (v >>> 32).toUInt32]
      | none => ls
    .ok (t.addConst id ty (← literal ty ls))
  | .OpConstantComposite, ty :: id :: xs | .OpSpecConstantComposite, ty :: id :: xs =>
    let ty ← t.ty ty
    let vs ← xs.mapM fun x => need s!"id {x} is not a constant" t.consts[x]?
    let t := t.addConst id ty (ofScalars ty (vs.flatMap (·.scalars)))
    .ok (if (t.decos.id id).builtIn = some .WorkgroupSize then { t with wgSizeConst := some id } else t)
  | .OpConstantNull, ty :: id :: _ =>
    let ty ← t.ty ty
    let ls ← match ty.shape with
      | some ls => .ok ls
      | none => .error (.unsupported s!"null constant of type {ty}")
    .ok (t.addConst id ty (ofScalars ty (ls.map zeroOf)))
  | .OpSpecConstantOp, ty :: id :: o :: args =>
    let ty ← t.ty ty
    let o ← need "opcode of OpSpecConstantOp" (Opcode.ofWord? o.toUInt16)
    .ok (t.addConst id ty (← t.specOp ty o args))
  | .OpUndef, ty :: id :: _ =>
    .ok { t with typeOf := t.typeOf.insert id (← t.ty ty), undefs := t.undefs.push id }
  | .OpVariable, ty :: id :: sc :: rest =>
    match ← t.ty ty with
    | .ptr _ p => .ok { t with
        typeOf := t.typeOf.insert id (.ptr (.ofWord sc) p)
        vars := t.vars.push ⟨id, .ofWord sc, p, t.decos.id id, rest.head?, t.coherentTypes.contains ty⟩ }
    | ty => .error (.malformed s!"variable {id} of type {ty}")
  | .OpLine, _ | .OpNoLine, _ | .OpExtInst, _ => .ok t
  | o, id :: _ =>
    if o.isType then setTy id (.other o.name) else .error (.unsupported s!"{o} at module level")
  | o, [] => .error (.malformed s!"{o} without operands")

def build (v : ModuleView) (spec : SpecMap := []) : M ModuleTable := do
  let decos ← DecoTable.build v
  let sets := v.extInstImports.filterMap fun i => i.resultId?.map (·, i.string?.getD "")
  v.globals.foldlM (fnStep spec) { decos, extSets := .ofList sets }

end ModuleTable

end LeanSpv.Lift
