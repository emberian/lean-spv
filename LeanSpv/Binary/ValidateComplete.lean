import LeanSpv.Binary.TypeRules
import LeanSpv.Lift.SsaValidate

/-!
# The complete validator for Vulkan compute modules (`LeanSpv.Binary.ValidateComplete`)

`validateVulkanComplete` takes a decoded module through every check this library has:

* `validateVulkan`: layout, ids, capabilities, blocks, addressing and memory model, workgroup size;
* `checkSsaAndCfg`: structured control flow, SSA dominance, and the parents and values of `OpPhi`;
* the place of local variables, which is the entry block of their function;
* the types of all instructions, with storage classes, access chains, scopes and memory semantics (`TypeRules`);
* types, constants, variables and functions at module level;
* the interface with Vulkan: descriptors, blocks and their layout, built-in inputs, the variables an entry point lists,
  and the call graph.

`validateVulkanComplete_sound` lists what an accepted module satisfies, in terms that do not mention the checker. A
module with an instruction that has no typing rule is refused. Not checked: that the members of a block are aligned
and do not overlap, limits of a device, and the rules of decorations that do not matter to compute shaders.
-/

namespace LeanSpv.Binary

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Cfg LeanSpv.Lift

-- Decide `∀ x ∈ l, P x` by looking at `l`, not at all 2 ^ 32 ids.
attribute [-instance] UInt32.instDecidableForall UInt32.instDecidableExists

/-! ## The environment -/

/-- Operand words after the result type and the result. -/
def Inst.args (i : Inst) : List UInt32 :=
  i.raw.operands.toList.drop (if i.op.hasResultType then 2 else if i.op.hasResultId then 1 else 0)

namespace TypeEnv

/-- Record a declaration at module level. -/
def addGlobal (Γ : TypeEnv) (i : Inst) : TypeEnv :=
  let id := i.resultId?.getD 0
  let type (d : TyDecl) : TypeEnv := { Γ with types := Γ.types.insert id d }
  match i.op, i.args with
  | .OpTypeVoid, _ => type .void
  | .OpTypeBool, _ => type .bool
  | .OpTypeInt, w :: s :: _ => type (.int w.toNat (s != 0))
  | .OpTypeFloat, [w] => type (.float w.toNat)
  | .OpTypeVector, [e, n] => type (.vector e n.toNat)
  | .OpTypeArray, [e, n] => type (.array e Γ.constNat[n]?)
  | .OpTypeRuntimeArray, [e] => type (.runtimeArray e)
  | .OpTypeStruct, ms => type (.struct ms)
  | .OpTypePointer, [sc, t] => type (.pointer (.ofWord sc) t)
  | .OpTypeFunction, r :: ps => type (.function r ps)
  | o, ws =>
    if o.isType then type (.other o) else match i.resultType? with
    | none => Γ
    | some t =>
      let Γ := { Γ with typeOf := Γ.typeOf.insert id t, consts := if o.isConstant || o == .OpUndef then Γ.consts.add id else Γ.consts }
      match o, Γ.types[t]?, ws with
      | .OpConstant, some (TyDecl.int _ _), [w] => { Γ with constNat := Γ.constNat.insert id w.toNat }
      | .OpConstant, some (TyDecl.int _ _), [lo, hi] => { Γ with constNat := Γ.constNat.insert id (lo.toNat + 2 ^ 32 * hi.toNat) }
      | _, _, _ => Γ

def addTyped (Γ : TypeEnv) (i : Inst) : TypeEnv := match i.resultType?, i.resultId? with
  | some t, some x => { Γ with typeOf := Γ.typeOf.insert x t }
  | _, _ => Γ

def addFunction (Γ : TypeEnv) (f : Function) : TypeEnv :=
  let Γ := { Γ with fnTypes := match f.header.args with | [_, t] => Γ.fnTypes.insert f.id t | _ => Γ.fnTypes }
  f.blocks.foldl (fun Γ b => b.body.foldl addTyped Γ) (f.params.foldl addTyped Γ)

def ofView (v : ModuleView) : TypeEnv :=
  v.functions.foldl addFunction (v.globals.foldl addGlobal
    { atomics64 := v.declaredCapsClosure.contains .Int64Atomics
      extSets := .ofList (v.extInstImports.filterMap fun i => i.resultId?.map (·, i.string?.getD "")) })

/-- `t` is the type of some value. -/
def valueType (Γ : TypeEnv) (t : Id) : Bool := match Γ.types[t]? with
  | none | some .void | some (.function ..) => false
  | _ => true

end TypeEnv

/-- Decorations that the interface rules ask for. -/
structure Decorated where
  block       : IdSet := {}
  bufferBlock : IdSet := {}
  stride      : IdSet := {}
  builtIn     : IdSet := {}
  set         : IdSet := {}
  binding     : IdSet := {}
  /-- Members with an `Offset`, by structure. -/
  offsets     : IdMap (List UInt32) := {}

namespace Decorated

def add (d : Decorated) (i : Inst) : Decorated := match i.op, i.raw.operands.toList with
  | .OpDecorate, x :: k :: _ => match Decoration.ofWord? k with
    | some .Block => { d with block := d.block.add x }
    | some .BufferBlock => { d with bufferBlock := d.bufferBlock.add x }
    | some .ArrayStride => { d with stride := d.stride.add x }
    | some .BuiltIn => { d with builtIn := d.builtIn.add x }
    | some .DescriptorSet => { d with set := d.set.add x }
    | some .Binding => { d with binding := d.binding.add x }
    | _ => d
  | .OpMemberDecorate, x :: m :: k :: _ =>
    if Decoration.ofWord? k = some .Offset then { d with offsets := d.offsets.insert x (m :: d.offsets.getD x []) } else d
  | _, _ => d

def ofView (v : ModuleView) : Decorated := v.annotations.foldl add {}

/-- Every array in the type has a stride, and every member of a structure an offset. -/
def laidOut (Γ : TypeEnv) (d : Decorated) : Nat → Id → Bool
  | 0, _ => false
  | fuel + 1, t => match Γ.types[t]? with
    | some (.array e _) | some (.runtimeArray e) => d.stride.contains t && laidOut Γ d fuel e
    | some (.struct ms) => ((List.range ms.length).all fun k => (d.offsets.getD t []).contains (.ofNat k)) &&
        ms.all (laidOut Γ d fuel)
    | some .bool | some .void | none => false
    | _ => true

end Decorated

/-- The element type of a descriptor array, or the type itself. -/
def TypeEnv.stripArrays (Γ : TypeEnv) : Nat → Id → Id
  | 0, t => t
  | fuel + 1, t => match Γ.types[t]? with
    | some (.array e _) | some (.runtimeArray e) => Γ.stripArrays fuel e
    | _ => t

def isRuntimeArray : TyDecl → Bool
  | .runtimeArray _ => true
  | _ => false

/-! ## Rules for module level -/

section
variable (Γ : TypeEnv)

/-- An instruction in a function that returns `ret` has a typing rule, and satisfies it. -/
def InstTyped (ret : Id) (i : Inst) : Prop :=
  Holds (ruleOf i.op) fun r => i.resultType?.all (fun t => (Γ.types[t]?).isSome) = true ∧ r.Holds Γ ret (i.resultType?.getD 0) i.args

/-- Declarations of types, constants and variables. -/
def GlobalOk (i : Inst) : Prop :=
  i.resultType?.all (fun t => (Γ.types[t]?).isSome) = true ∧ match i.op, i.args with
  | .OpTypeInt, [_, s] => s ≤ 1
  | .OpTypeVector, [e, n] => Holds ((Γ.types[e]?).bind TypeEnv.scalar?) fun _ => 2 ≤ n ∧ n ≤ 4
  | .OpTypeArray, [e, n] => Γ.valueType e = true ∧ IsInt Γ n ∧ Γ.consts.contains n = true ∧ Γ.constNat[n]? ≠ some 0
  | .OpTypeRuntimeArray, [e] => Γ.valueType e = true
  | .OpTypeStruct, ms => (∀ m ∈ ms, Γ.valueType m = true) ∧
      ∀ m ∈ ms.dropLast, (Γ.types[m]?).any isRuntimeArray = false
  | .OpTypePointer, [_, t] => (Γ.types[t]?).isSome = true
  | .OpTypeFunction, r :: ps => (Γ.types[r]?).isSome = true ∧ ∀ p ∈ ps, Γ.valueType p = true
  | .OpConstantTrue, _ | .OpConstantFalse, _ | .OpSpecConstantTrue, _ | .OpSpecConstantFalse, _ =>
      Res Γ (i.resultType?.getD 0) (· = { kind := .bool })
  | .OpConstant, _ | .OpSpecConstant, _ => Res Γ (i.resultType?.getD 0) fun r => r.kind ≠ .bool ∧ r.isVec = false
  | .OpConstantComposite, xs | .OpSpecConstantComposite, xs =>
      (∀ x ∈ xs, Γ.consts.contains x = true) ∧ Constituents Γ (i.resultType?.getD 0) true xs
  | .OpConstantNull, _ => Γ.valueType (i.resultType?.getD 0) = true
  | .OpSpecConstantOp, o :: xs => (∀ x ∈ i.argIds, Γ.consts.contains x = true) ∧
      Holds ((Opcode.ofWord? o.toUInt16).bind ruleOf) fun r => r.Holds Γ 0 (i.resultType?.getD 0) xs
  | .OpVariable, ws => Rule.variable.Holds Γ 0 (i.resultType?.getD 0) ws
  | .OpUndef, _ => Γ.valueType (i.resultType?.getD 0) = true
  | _, _ => True

/-- A function has the type it names. -/
def FunctionOk (f : Function) : Prop := Holds ((Γ.fnTypes[f.id]?).bind (Γ.types[·]?)) fun
  | .function r ps => f.header.resultType? = some r ∧
      (f.params.filter (·.op == .OpFunctionParameter)).map (·.resultType?) = ps.map some
  | _ => False

/-- A variable at module level is one that a compute shader can have in its storage class, and is decorated as Vulkan
asks. -/
def VariableOk (d : Decorated) (i : Inst) : Prop :=
  let x := i.resultId?.getD 0
  let slot := d.set.contains x = true ∧ d.binding.contains x = true
  Holds (Γ.types[i.resultType?.getD 0]?) fun
    | .pointer sc q =>
      let t := Γ.stripArrays 4 q
      match sc with
      | .storageBuffer => slot ∧ d.block.contains t = true ∧ d.laidOut Γ 32 t = true
      | .uniform => slot ∧ (d.block.contains t = true ∨ d.bufferBlock.contains t = true) ∧ d.laidOut Γ 32 t = true
      | .pushConstant => d.block.contains q = true ∧ d.laidOut Γ 32 q = true
      | .uniformConstant => slot
      | .input => d.builtIn.contains x = true
      | .workgroup | .private_ => True
      | _ => False
    | _ => False

instance (ret : Id) (i : Inst) : Decidable (InstTyped Γ ret i) := by unfold InstTyped; infer_instance
instance (i : Inst) : Decidable (GlobalOk Γ i) := by
  unfold GlobalOk
  refine @instDecidableAnd _ _ inferInstance ?_
  split <;> decide_cases
instance (f : Function) : Decidable (FunctionOk Γ f) := by unfold FunctionOk; decide_cases
instance (d : Decorated) (i : Inst) : Decidable (VariableOk Γ d i) := by
  unfold VariableOk; dsimp only; decide_cases

end

/-- A decorated member exists. -/
def MemberDecorationOk (Γ : TypeEnv) (i : Inst) : Prop := match i.op, i.args with
  | .OpMemberDecorate, x :: m :: _ => Holds Γ.types[x]? fun
    | .struct ms => m.toNat < ms.length
    | _ => False
  | _, _ => True

instance (Γ : TypeEnv) (i : Inst) : Decidable (MemberDecorationOk Γ i) := by unfold MemberDecorationOk; split <;> decide_cases

/-- Capabilities of OpenCL and of linking, which no Vulkan device has. -/
def notVulkan : List Capability :=
  [.Addresses, .Linkage, .Kernel, .Vector16, .Float16Buffer, .Pipes, .DeviceEnqueue, .LiteralSampler, .GenericPointer]

/-! ## Calls and interfaces -/

/-- Functions called in the body of `f`. -/
def ModuleView.callees (v : ModuleView) (f : Id) : List Id := match v.functions.find? (·.id == f) with
  | some g => g.blocks.flatMap fun b => b.body.filterMap fun i => if i.op == .OpFunctionCall then i.args.head? else none
  | none => []

/-- `g` is `f`, or `f` calls it, directly or not. -/
def Calls (v : ModuleView) (f g : Id) : Prop := PathIn v.callees anyNode f g

/-- Module-scope variables that the body of `f` mentions. Before SPIR-V 1.4 only inputs belong to an interface. -/
def ModuleView.interfaceVars (v : ModuleView) (f : Function) : List Id :=
  let vars := v.globals.filterMap fun i =>
    if i.op == .OpVariable && (decide (0x10400 ≤ v.header.version) || i.storageClass? == some .input) then i.resultId? else none
  let used := IdSet.ofList (f.blocks.flatMap fun b => (b.body ++ [b.terminator]).flatMap (·.argIds))
  vars.filter used.contains

/-- `f` is a function without parameters or result. -/
def MainType (Γ : TypeEnv) (f : Id) : Prop := Holds ((Γ.fnTypes[f]?).bind (Γ.types[·]?)) fun
  | .function r ps => ps = [] ∧ Γ.types[r]? = some .void
  | _ => False

instance (Γ : TypeEnv) : DecidablePred (MainType Γ) := fun f => by unfold MainType; decide_cases

/-- What Vulkan asks of an entry point. -/
structure EntryOk (Γ : TypeEnv) (v : ModuleView) (i : Inst) : Prop where
  compute : (i.firstOfKind? .ExecutionModel).bind ExecutionModel.ofWord? = some .GLCompute
  /-- It is a function without parameters or result. -/
  type : Holds i.argIds.head? (MainType Γ)
  /-- It lists the variables that it and the functions it calls use. -/
  interface : ∀ f ∈ i.argIds.head?, ∀ g ∈ v.functions, Calls v f g.id → ∀ x ∈ v.interfaceVars g, x ∈ i.argIds.drop 1

/-- No function calls itself, directly or not. -/
def NoRecursion (v : ModuleView) : Prop := ∀ f ∈ v.functions, ∀ g ∈ v.callees f.id, ¬ Calls v g f.id

/-- What tells apart declarations of types that may not be repeated: all but arrays, structures and pointers. -/
def typeKey (i : Inst) : Option (Opcode × List UInt32) :=
  if i.op.isType && !([.OpTypeArray, .OpTypeRuntimeArray, .OpTypeStruct, .OpTypePointer].contains i.op)
  then some (i.op, i.args) else none

/-- **What `validateVulkanComplete` establishes** about a module `m` and its view `v`. -/
structure ValidVulkanComplete (m : RawModule) (v : ModuleView) : Prop where
  /-- §2.4 layout, ids, capabilities, blocks and the Vulkan environment. -/
  vulkan    : ValidVulkanView m v
  /-- Module-level definitions come before their uses. -/
  ordered   : GlobalsOrdered v
  /-- The control flow of every function is structured. -/
  structured : ∀ f ∈ v.functions, f.blocks ≠ [] → StructurallyValid (ofFunction f)
  /-- Definitions dominate uses, and the values of an `OpPhi` are available at the end of its parents. -/
  ssa       : ∀ f ∈ v.functions, f.blocks ≠ [] → SsaValid v f
  /-- An `OpPhi` lists each predecessor of its block once, and nothing else. -/
  phis      : ∀ f ∈ v.functions, f.blocks ≠ [] → phisComplete (ofFunction f)
  /-- Every instruction of every function is well-typed. -/
  typed     : ∀ f ∈ v.functions, ∀ b ∈ f.blocks, ∀ i ∈ b.body ++ [b.terminator],
    InstTyped (.ofView v) (f.header.resultType?.getD 0) i
  /-- "All OpVariable instructions in a function must be the first instructions in the first block", so that a loop
  does not allocate one again. -/
  locals    : ∀ f ∈ v.functions, ∀ b ∈ f.blocks.drop 1, ∀ i ∈ b.body, i.op ≠ .OpVariable
  globals   : ∀ i ∈ v.globals, GlobalOk (.ofView v) i
  decorations : ∀ i ∈ v.annotations, MemberDecorationOk (.ofView v) i
  capabilities : ∀ c ∈ v.declaredCaps, c ∉ notVulkan
  uniqueTypes : (v.globals.filterMap typeKey).Nodup
  functions : ∀ f ∈ v.functions, FunctionOk (.ofView v) f
  /-- Storage classes, descriptors, blocks and built-ins of module-scope variables. -/
  variables : ∀ i ∈ v.globals, i.op = .OpVariable → VariableOk (.ofView v) (.ofView v) i
  entries   : v.entryPoints ≠ [] ∧ ∀ i ∈ v.entryPoints, EntryOk (.ofView v) v i
  recursion : NoRecursion v

/-! ## The validator -/

inductive ValidationError where
  | vulkan (error : VulkanValidateError)
  | ssa (error : SsaError)
  /-- No rule for the opcode, or its rule is violated. -/
  | noRule (function : Id) (op : Opcode)
  | typing (function : Id) (op : Opcode) (result : Id) (rule : Rule) (operands : List (Option TyDecl))
  /-- An `OpVariable` outside the entry block of its function. -/
  | localVariable (function : Id) (id : Id)
  | global (op : Opcode) (id : Id)
  | decoration (target : Id)
  | capability (c : Capability)
  | duplicateType
  | functionType (function : Id)
  | variable (id : Id) (sc : Option Core.StorageClass)
  | noEntry
  | entryPoint (function : Id) (what : String)
  | recursion (function : Id)
  deriving DecidableEq, Repr, Inhabited

/-- What an error message says of a rule. -/
def Rule.describe : Rule → String
  | .ints _ => "integer operands must have the dimension and width of the result"
  | .unsigned2 => "operands and result must have one unsigned integer type"
  | .floats _ => "operands and result must have one floating-point type"
  | .shift => "base and result must be integers of one width and dimension, and the shift an integer of that dimension"
  | .bitInsert | .bitExtract | .bitReverse => "base and result must have one 32-bit integer type"
  | .bitCount => "the operand must be a 32-bit integer of the dimension of the result"
  | .bools _ => "operands and result must have one Boolean type"
  | .anyAll => "the operand must be a vector of Booleans"
  | .compareInts => "comparison of integers of one width and dimension must give Booleans of that dimension"
  | .compareFloats | .testFloat => "comparison of floating-point values of one type must give Booleans of that dimension"
  | .convert .. => "kinds, dimensions or widths do not fit the conversion"
  | .bitcast => "operand and result must have the same number of bits"
  | .pointerToInt | .intToPointer => "conversion between a physical address and an unsigned integer"
  | .select => "the objects must have the type of the result, and the condition must be Boolean"
  | .extended _ => "the result must be a pair of the type of the operands"
  | .dot | .scale => "vectors of floating-point components expected"
  | .construct => "the constituents do not make up the result"
  | .extract | .insert | .shuffle | .extractDynamic | .insertDynamic => "component, index or result does not fit the composite"
  | .copyObject | .copyLogical => "operand and result types do not match"
  | .load => "the result must have the type that the pointer points to, and the memory operands must be for a load"
  | .store => "the value must have the type that the pointer points to, in a storage class that can be written"
  | .copyMemory => "both pointers must point to one type, the target in a storage class that can be written"
  | .accessChain => "the indices must lead from the base to the type and storage class of the result"
  | .arrayLength => "the last member of the structure must be a runtime array"
  | .variable => "the result must be a pointer in the storage class of the variable, and the initializer a constant"
  | .atomic .. | .atomicLoad | .atomicStore | .atomicExchange | .atomicCompare =>
    "atomic access needs a scalar in a shared storage class, a constant scope and constant semantics"
  | .elect | .vote | .voteEqual | .ballot | .inverseBallot | .ballotBit | .ballotCount | .ballotFind | .broadcast
  | .broadcastFirst | .laneShuffle | .groupArith .. => "operands or result do not fit the subgroup operation, whose scope must be Subgroup"
  | .controlBarrier | .memoryBarrier => "scopes and semantics must be constants that Vulkan allows"
  | .phi => "every variable must have the type of the result"
  | .branchConditional => "the condition must be a Boolean"
  | .switch => "the selector must be an integer"
  | .return_ | .returnValue => "the function returns another type"
  | .call => "arguments or result do not fit the type of the function"
  | .extInst => "operands do not fit the extended instruction, or it has no rule"
  | .undef => "the result must have the type of a value"
  | .none_ => "nothing to check"

instance : ToString ValidationError where
  toString
    | .vulkan e => toString e
    | .ssa e => toString e
    | .noRule f o => s!"function {f}: no typing rule for {o}"
    | .typing f o r k ts => s!"function {f}: {o}{if r = 0 then "" else s!" (id {r})"}: {k.describe}; operand types: {(repr ts).pretty 1000}"
    | .localVariable f i => s!"function {f}: variable {i} is not declared in the entry block"
    | .global o i => s!"{o} (id {i}) is not a valid declaration"
    | .decoration x => s!"OpMemberDecorate of a member that type {x} does not have"
    | .capability c => s!"Vulkan: capability {c.name} is not allowed"
    | .duplicateType => "a type that is neither an aggregate nor a pointer is declared twice"
    | .functionType f => s!"function {f} does not have the type it names"
    | .variable i sc => s!"variable {i} of storage class {(repr sc).pretty 1000} is not one that Vulkan allows, or lacks decorations"
    | .noEntry => "the module has no entry point"
    | .entryPoint f w => s!"entry point {f}: {w}"
    | .recursion f => s!"function {f} calls itself"

/-- A module that has passed, with its view and the types of its ids. -/
structure ValidatedVulkanModule where
  module : RawModule
  view   : ModuleView
  types  : TypeEnv

/-- `.error e` unless `p`. -/
def demand (p : Prop) [Decidable p] (e : ValidationError) : Except ValidationError Unit := if p then .ok () else .error e

theorem demand_ok {p : Prop} [Decidable p] {e : ValidationError} (h : demand p e = .ok ()) : p := by
  unfold demand at h; split at h
  · assumption
  · cases h

def typeError (Γ : TypeEnv) (f : Id) (i : Inst) : ValidationError := match ruleOf i.op with
  | none => .noRule f i.op
  | some r => .typing f i.op (i.resultId?.getD 0) r (i.argIds.map Γ.declOf?)

/-- Everything `f` calls; `none` if the search was cut short, which its fuel does not allow. -/
def callClosure (v : ModuleView) (f : Id) : Option (List Id) :=
  let l := reachList v.callees anyNode (v.functions.length + 1) f
  if closedFrom v.callees anyNode f l then some l else none

theorem callClosure_iff {v : ModuleView} {f : Id} {l : List Id} (h : callClosure v f = some l) (g : Id) :
    g ∈ l ↔ Calls v f g := by
  unfold callClosure at h
  dsimp only at h
  split at h
  · rename_i hc; cases h; exact mem_reachList_iff hc
  · cases h

def checkEntry (Γ : TypeEnv) (v : ModuleView) (i : Inst) : Except ValidationError Unit := do
  let f := i.argIds.head?
  demand ((i.firstOfKind? .ExecutionModel).bind ExecutionModel.ofWord? = some .GLCompute)
    (.entryPoint (f.getD 0) "the execution model is not GLCompute")
  demand (Holds f (MainType Γ)) (.entryPoint (f.getD 0) "it must have neither parameters nor a result")
  checkAll (fun f => match callClosure v f with
    | none => .error (.recursion f)
    | some l => checkAll (fun g => if l.contains g.id then
        checkAll (fun x => demand (x ∈ i.argIds.drop 1) (.entryPoint f s!"variable {x} is used but not in the interface"))
          (v.interfaceVars g) else .ok ()) v.functions) f.toList

def checkRecursion (v : ModuleView) : Except ValidationError Unit :=
  checkAll (fun f => checkAll (fun g => match callClosure v g with
    | none => .error (.recursion f.id)
    | some l => demand (¬ f.id ∈ l) (.recursion f.id)) (v.callees f.id)) v.functions

/-- Everything after `checkSsaAndCfg`. -/
def checkTyping (Γ : TypeEnv) (v : ModuleView) : Except ValidationError Unit := do
  checkAll (fun c => demand (c ∉ notVulkan) (.capability c)) v.declaredCaps
  checkAll (fun i => demand (GlobalOk Γ i) (.global i.op (i.resultId?.getD 0))) v.globals
  checkAll (fun i => demand (MemberDecorationOk Γ i) (.decoration (i.args.headD 0))) v.annotations
  demand (v.globals.filterMap typeKey).Nodup .duplicateType
  checkAll (fun f => demand (FunctionOk Γ f) (.functionType f.id)) v.functions
  checkAll (fun f => checkAll (fun b => checkAll (fun i =>
    demand (i.op ≠ .OpVariable) (.localVariable f.id (i.resultId?.getD 0))) b.body) (f.blocks.drop 1)) v.functions
  checkAll (fun f => checkAll (fun b => checkAll (fun i =>
    demand (InstTyped Γ (f.header.resultType?.getD 0) i) (typeError Γ f.id i)) (b.body ++ [b.terminator])) f.blocks) v.functions

def checkInterface (Γ : TypeEnv) (v : ModuleView) : Except ValidationError Unit := do
  let d := Decorated.ofView v
  checkAll (fun i => demand (i.op = .OpVariable → VariableOk Γ d i) (.variable (i.resultId?.getD 0) i.storageClass?)) v.globals
  demand (v.entryPoints ≠ []) .noEntry
  checkAll (checkEntry Γ v) v.entryPoints
  checkRecursion v

/-- **The validator.** -/
def validateVulkanComplete (m : RawModule) : Except ValidationError ValidatedVulkanModule :=
  match validateVulkan m with
  | .error e => .error (.vulkan e)
  | .ok v => match checkSsaAndCfg v with
    | .error e => .error (.ssa e)
    | .ok () =>
      let Γ := TypeEnv.ofView v
      match checkTyping Γ v with
      | .error e => .error e
      | .ok () => match checkInterface Γ v with
        | .error e => .error e
        | .ok () => .ok ⟨m, v, Γ⟩

/-! ## Soundness -/

theorem checkEntry_ok {Γ : TypeEnv} {v : ModuleView} {i : Inst} (h : checkEntry Γ v i = .ok ()) : EntryOk Γ v i := by
  simp only [checkEntry, seq_ok] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨demand_ok h1, demand_ok h2, fun f hf g hg hc x hx => ?_⟩
  have h4 := checkAll_ok h3 f (by simpa using hf)
  split at h4
  · cases h4
  · rename_i l hl
    have h5 := checkAll_ok h4 g hg
    rw [ite_eq_left (by simpa using (callClosure_iff hl _).mpr hc)] at h5
    exact demand_ok (checkAll_ok h5 x hx)

theorem checkRecursion_ok {v : ModuleView} (h : checkRecursion v = .ok ()) : NoRecursion v := by
  intro f hf g hg hc
  have h1 := checkAll_ok (checkAll_ok h f hf) g hg
  split at h1
  · cases h1
  · rename_i l hl
    exact demand_ok h1 ((callClosure_iff hl _).mpr hc)

/-- **Soundness**: an accepted module satisfies every rule of `ValidVulkanComplete`. -/
theorem validateVulkanComplete_sound {m : RawModule} {r : ValidatedVulkanModule} (h : validateVulkanComplete m = .ok r) :
    r.module = m ∧ r.types = .ofView r.view ∧ ValidVulkanComplete m r.view := by
  unfold validateVulkanComplete at h
  split at h
  · cases h
  rename_i v h1
  split at h
  · cases h
  rename_i h2
  dsimp only at h
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  cases h
  obtain ⟨s1, s2⟩ := checkSsaAndCfg_sound h2
  simp only [checkTyping, seq_ok] at h3
  obtain ⟨t0, t1, t5, t2, t3, t6, t4⟩ := h3
  simp only [checkInterface, seq_ok] at h4
  obtain ⟨i1, i2, i3, i4⟩ := h4
  exact ⟨rfl, rfl, {
    vulkan := validateVulkan_sound h1
    ordered := s1
    structured := fun f hf hb => (s2 f hf hb).1
    ssa := fun f hf hb => (s2 f hf hb).2
    phis := fun f hf hb => phi_parents_exact h2 hf hb
    typed := fun f hf b hb i hi => demand_ok (checkAll_ok (checkAll_ok (checkAll_ok t4 f hf) b hb) i hi)
    locals := fun f hf b hb i hi => demand_ok (checkAll_ok (checkAll_ok (checkAll_ok t6 f hf) b hb) i hi)
    globals := fun i hi => demand_ok (checkAll_ok t1 i hi)
    decorations := fun i hi => demand_ok (checkAll_ok t5 i hi)
    capabilities := fun c hc => demand_ok (checkAll_ok t0 c hc)
    uniqueTypes := demand_ok t2
    functions := fun f hf => demand_ok (checkAll_ok t3 f hf)
    variables := fun i hi => demand_ok (checkAll_ok i1 i hi)
    entries := ⟨demand_ok i2, fun i hi => checkEntry_ok (checkAll_ok i3 i hi)⟩
    recursion := checkRecursion_ok i4 }⟩

#leanspv_verify_axioms validateVulkanComplete_sound

end LeanSpv.Binary
