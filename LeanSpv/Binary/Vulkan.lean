import LeanSpv.Binary.Validate

/-!
# The Vulkan environment

`validateVulkan` adds to `validate` the requirements a Vulkan implementation places on every compute
module: addressing model, memory model and workgroup size.
-/

namespace LeanSpv.Binary

open LeanSpv.Core LeanSpv.Grammar

namespace ModuleView

def addressingModel? (v : ModuleView) : Option AddressingModel :=
  (v.memoryModel.firstOfKind? .AddressingModel).bind AddressingModel.ofWord?

def memoryModelKind? (v : ModuleView) : Option MemoryModel :=
  (v.memoryModel.firstOfKind? .MemoryModel).bind MemoryModel.ofWord?

/-- Function ids of the `GLCompute` entry points. -/
def computeEntries (v : ModuleView) : List Id :=
  v.entryPoints.filterMap fun i =>
    if (i.firstOfKind? .ExecutionModel).bind ExecutionModel.ofWord? = some .GLCompute
    then i.firstOfKind? .IdRef else none

/-- The module-level instruction that defines `x`. -/
def globalDef? (v : ModuleView) (x : Id) : Option Inst :=
  v.globals.find? fun i => i.resultId? = some x

/-- `x` is a scalar constant, and not zero as far as the module says. A specialization constant counts
with its default; the value of an `OpSpecConstantOp` is left open. -/
def isPositiveConstant (v : ModuleView) (x : Id) : Bool :=
  match v.globalDef? x with
  | some i => match i.op with
    | .OpConstant | .OpSpecConstant =>
      i.operands.any fun o => o.kind == .LiteralContextDependentNumber && o.words.any (· != 0)
    | .OpSpecConstantOp => true
    | _ => false
  | none => false

/-- `x` is a composite of three such constants. -/
def isPositiveSize (v : ModuleView) (x : Id) : Bool :=
  match v.globalDef? x with
  | some i => (i.op == .OpConstantComposite || i.op == .OpSpecConstantComposite) &&
      i.argIds.length == 3 && i.argIds.all v.isPositiveConstant
  | none => false

/-- Objects decorated with `BuiltIn WorkgroupSize`. They take precedence over execution modes. -/
def workgroupSizes (v : ModuleView) : List Id :=
  v.annotations.filterMap fun i =>
    if i.op = .OpDecorate ∧ (i.firstOfKind? .BuiltIn).bind BuiltIn.ofWord? = some .WorkgroupSize
    then i.firstOfKind? .IdRef else none

/-- `i` gives the function `f` a workgroup size: `LocalSize` with three literals, or `LocalSizeId`
with three constants. -/
def isSizeMode (f : Id) (i : Inst) : Bool :=
  i.firstOfKind? .IdRef == some f &&
    match i.op, (i.firstOfKind? .ExecutionMode).bind ExecutionMode.ofWord? with
    | .OpExecutionMode, some .LocalSize | .OpExecutionModeId, some .LocalSizeId => true
    | _, _ => false

/-- All three sizes are positive. -/
def isPositiveMode (v : ModuleView) (i : Inst) : Bool :=
  if i.op = .OpExecutionModeId then i.argIds.length == 4 && (i.argIds.drop 1).all v.isPositiveConstant
  else
    let sizes := i.operands.toList.filter (·.kind == .LiteralInteger)
    sizes.length == 3 && sizes.all (·.words.all (· != 0))

end ModuleView

inductive VulkanValidateError where
  | invalid (error : ValidateError)
  /-- VUID-StandaloneSpirv-None-04635 -/
  | addressingModel (model : Option AddressingModel)
  /-- The Vulkan memory model and the capability `VulkanMemoryModel` come only together. -/
  | memoryModel (model : Option MemoryModel) (declared : Bool)
  /-- VUID-StandaloneSpirv-LocalSize-06426 -/
  | noLocalSize (entry : Id)
  /-- A dimension of the workgroup is zero or not a constant. -/
  | badLocalSize (entry : Id)
  deriving DecidableEq, Repr, Inhabited

instance : ToString VulkanValidateError where
  toString
    | .invalid e => toString e
    | .addressingModel m => s!"Vulkan: addressing model {(m.map (·.name)).getD "?"} is neither Logical nor PhysicalStorageBuffer64 with PhysicalStorageBufferAddresses"
    | .memoryModel m true => s!"Vulkan: capability VulkanMemoryModel is declared, but the memory model is {(m.map (·.name)).getD "?"}"
    | .memoryModel _ false => "Vulkan: memory model Vulkan without capability VulkanMemoryModel"
    | .noLocalSize f => s!"Vulkan: compute entry point {f} has no LocalSize, LocalSizeId or WorkgroupSize"
    | .badLocalSize f => s!"Vulkan: compute entry point {f} has a workgroup dimension that is zero or not constant"

/-- The workgroup size of the compute entry point `f` is given and positive. -/
def LocalSizeOk (v : ModuleView) (f : Id) : Prop :=
  (v.workgroupSizes ≠ [] ∧ ∀ x ∈ v.workgroupSizes, v.isPositiveSize x = true) ∨
  (v.workgroupSizes = [] ∧ (∃ i ∈ v.executionModes, ModuleView.isSizeMode f i = true) ∧
    ∀ i ∈ v.executionModes, ModuleView.isSizeMode f i = true → v.isPositiveMode i = true)

def checkLocalSize (v : ModuleView) (f : Id) : Bool :=
  let ws := v.workgroupSizes
  (!ws.isEmpty && ws.all v.isPositiveSize) ||
  (ws.isEmpty && v.executionModes.any (ModuleView.isSizeMode f) &&
    v.executionModes.all fun i => !ModuleView.isSizeMode f i || v.isPositiveMode i)

instance (v : ModuleView) (f : Id) : Decidable (LocalSizeOk v f) :=
  decidable_of_iff (checkLocalSize v f = true) (by
    simp only [checkLocalSize, LocalSizeOk, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.isEmpty_iff, List.all_eq_true, List.any_eq_true]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2, fun i hi hs => (h3 i hi).resolve_left (by simp [hs])⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact .inl ⟨h1, h2⟩
      · refine .inr ⟨⟨h1, h2⟩, fun i hi => ?_⟩
        by_cases hs : ModuleView.isSizeMode f i = true
        · exact .inr (h3 i hi hs)
        · exact .inl (Bool.eq_false_iff.mpr hs))

def AddressingOk (v : ModuleView) : Prop :=
  v.addressingModel? = some .Logical ∨
    (v.addressingModel? = some .PhysicalStorageBuffer64 ∧
      Capability.PhysicalStorageBufferAddresses ∈ v.declaredCapsClosure)

instance (v : ModuleView) : Decidable (AddressingOk v) := inferInstanceAs (Decidable (_ ∨ _))

def MemoryModelOk (v : ModuleView) : Prop :=
  Capability.VulkanMemoryModel ∈ v.declaredCapsClosure ↔ v.memoryModelKind? = some .Vulkan

instance (v : ModuleView) : Decidable (MemoryModelOk v) := inferInstanceAs (Decidable (_ ↔ _))

/-- What `validateVulkan` establishes. -/
structure ValidVulkanView (m : RawModule) (v : ModuleView) : Prop where
  valid       : ValidView m v
  addressing  : AddressingOk v
  memoryModel : MemoryModelOk v
  localSize   : ∀ f ∈ v.computeEntries, LocalSizeOk v f

def localSizeError (v : ModuleView) (f : Id) : VulkanValidateError :=
  if v.workgroupSizes = [] ∧ v.executionModes.all (!ModuleView.isSizeMode f ·) then .noLocalSize f
  else .badLocalSize f

def validateVulkan (m : RawModule) : Except VulkanValidateError ModuleView :=
  match validate m with
  | .error e => .error (.invalid e)
  | .ok v =>
    if ¬ AddressingOk v then .error (.addressingModel v.addressingModel?)
    else if ¬ MemoryModelOk v then
      .error (.memoryModel v.memoryModelKind? (decide (.VulkanMemoryModel ∈ v.declaredCapsClosure)))
    else
      match checkAll (fun f => if LocalSizeOk v f then .ok () else .error (localSizeError v f))
          v.computeEntries with
      | .error e => .error e
      | .ok () => .ok v

theorem validateVulkan_sound {m : RawModule} {v : ModuleView} (h : validateVulkan m = .ok v) :
    ValidVulkanView m v := by
  unfold validateVulkan at h
  split at h
  · simp at h
  rename_i v' hv
  split at h
  · simp at h
  rename_i ha
  split at h
  · simp at h
  rename_i hm
  split at h
  · simp at h
  rename_i hs
  cases h
  refine ⟨validate_sound hv, Decidable.not_not.mp ha, Decidable.not_not.mp hm, ?_⟩
  intro f hf
  have := checkAll_ok hs f hf
  split at this
  · assumption
  · simp at this

#leanspv_verify_axioms validateVulkan_sound

end LeanSpv.Binary
