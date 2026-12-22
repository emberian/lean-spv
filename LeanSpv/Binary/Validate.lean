import LeanSpv.Binary.Operands
import Std.Data.HashSet

/-!
# Logical layout, ids and blocks

`validate` splits a `RawModule` into the sections of the SPIR-V specification §2.4 and its functions
into basic blocks, then checks ids and branch targets. `validate_sound` states what acceptance
gives; in particular the view, flattened, is the original instruction stream.
-/

namespace LeanSpv.Binary

open LeanSpv.Core LeanSpv.Grammar

/-! ## Opcode classes -/

/-- Instructions that end a basic block. -/
def isTerminator : Opcode → Bool
  | .OpBranch | .OpBranchConditional | .OpSwitch | .OpReturn | .OpReturnValue | .OpKill
  | .OpUnreachable | .OpTerminateInvocation | .OpAbortKHR | .OpIgnoreIntersectionKHR
  | .OpTerminateRayKHR | .OpEmitMeshTasksEXT => true
  | _ => false

def isMerge : Opcode → Bool
  | .OpSelectionMerge | .OpLoopMerge => true
  | _ => false

def isLine : Opcode → Bool
  | .OpLine | .OpNoLine => true
  | _ => false

def isExtInst : Opcode → Bool
  | .OpExtInst | .OpExtInstWithForwardRefsKHR => true
  | _ => false

def isVariable : Opcode → Bool
  | .OpVariable | .OpUntypedVariableKHR => true
  | _ => false

/-- Function and block boundaries. -/
def isBoundary : Opcode → Bool
  | .OpFunction | .OpFunctionParameter | .OpFunctionEnd | .OpLabel => true
  | _ => false

def isCapability : Opcode → Bool
  | .OpCapability | .OpConditionalCapabilityINTEL => true
  | _ => false

def isExtension : Opcode → Bool
  | .OpExtension | .OpConditionalExtensionINTEL => true
  | _ => false

def isEntryPoint : Opcode → Bool
  | .OpEntryPoint | .OpConditionalEntryPointINTEL => true
  | _ => false

def isExecutionMode : Opcode → Bool
  | .OpExecutionMode | .OpExecutionModeId => true
  | _ => false

def isSource : Opcode → Bool
  | .OpString | .OpSource | .OpSourceContinued | .OpSourceExtension => true
  | _ => false

def isName : Opcode → Bool
  | .OpName | .OpMemberName => true
  | _ => false

def isAnnotation (o : Opcode) : Bool := o.instClass == .Annotation

/-- Types, constants, global variables, and what may stand between them. -/
def isGlobal (o : Opcode) : Bool :=
  o.isType || o.isConstant || isVariable o || isLine o || isExtInst o ||
    match o with
    | .OpUndef | .OpAsmTargetINTEL | .OpAsmINTEL => true
    | _ => false

/-- Instructions that only a module-level section can hold. -/
def isModuleOnly (o : Opcode) : Bool :=
  isCapability o || isExtension o || o == .OpExtInstImport || o == .OpMemoryModel ||
    isEntryPoint o || isExecutionMode o || isSource o || isName o || o == .OpModuleProcessed ||
    isAnnotation o || o.isType || o.isConstant

/-! ## The view -/

structure BasicBlock where
  /-- Debug lines before the label. -/
  lead       : List Inst
  label      : Inst
  /-- Everything between label and terminator, including a merge instruction. -/
  body       : List Inst
  terminator : Inst
  deriving Repr, Inhabited

structure Function where
  /-- Debug lines and non-semantic instructions before `OpFunction`. -/
  lead   : List Inst
  header : Inst
  /-- `OpFunctionParameter`s, with any debug lines among or directly after them. -/
  params : List Inst
  /-- Empty for a declaration. -/
  blocks : List BasicBlock
  /-- Debug lines before `OpFunctionEnd`. -/
  tail   : List Inst
  footer : Inst
  deriving Repr, Inhabited

/-- A module split into the sections of §2.4, in order. -/
structure ModuleView where
  header         : RawHeader
  capabilities   : List Inst
  extensions     : List Inst
  extInstImports : List Inst
  memoryModel    : Inst
  entryPoints    : List Inst
  executionModes : List Inst
  sources        : List Inst
  names          : List Inst
  processed      : List Inst
  annotations    : List Inst
  /-- Types, constants and global variables. -/
  globals        : List Inst
  functions      : List Function
  /-- Debug lines and non-semantic instructions after the last function. -/
  trailing       : List Inst
  deriving Repr, Inhabited

namespace BasicBlock

def flatten (b : BasicBlock) : List Inst := b.lead ++ b.label :: (b.body ++ [b.terminator])

def id (b : BasicBlock) : Id := (b.label.resultId?).getD 0

/-- The merge instruction, which must directly precede the terminator. -/
def merge? (b : BasicBlock) : Option Inst := b.body.getLast?.filter (isMerge ·.op)

/-- Successor blocks, in operand order. -/
def successors (b : BasicBlock) : List Id :=
  match b.terminator.op with
  | .OpBranch => b.terminator.argIds
  | .OpBranchConditional | .OpSwitch => b.terminator.argIds.drop 1
  | _ => []

/-- Merge block, and continue target of a loop. -/
def mergeTargets (b : BasicBlock) : List Id := (b.merge?.map (·.argIds)).getD []

end BasicBlock

namespace Function

def flatten (f : Function) : List Inst :=
  f.lead ++ f.header :: (f.params ++ (f.blocks.flatMap (·.flatten) ++ (f.tail ++ [f.footer])))

def id (f : Function) : Id := (f.header.resultId?).getD 0

def labels (f : Function) : List Id := f.blocks.map (·.id)

end Function

namespace ModuleView

/-- All instructions in file order. -/
def flatten (v : ModuleView) : List Inst :=
  v.capabilities ++ (v.extensions ++ (v.extInstImports ++ (v.memoryModel :: (v.entryPoints ++
    (v.executionModes ++ (v.sources ++ (v.names ++ (v.processed ++ (v.annotations ++ (v.globals ++
      (v.functions.flatMap (·.flatten) ++ v.trailing)))))))))))

/-- Result ids, in order of definition. -/
def definedIds (v : ModuleView) : List Id := v.flatten.filterMap (·.resultId?)

end ModuleView

/-! ## Errors -/

inductive ValidateError where
  | badVersion (word : UInt32)
  | inst (index : Nat) (error : InstError)
  | missingMemoryModel
  /-- `op` cannot stand here; `expected` says what could. -/
  | misplaced (op : Opcode) (expected : String)
  | unexpectedEnd (expected : String)
  | idOutOfBounds (op : Opcode) (id bound : Id)
  | duplicateId (id : Id)
  | undefinedId (op : Opcode) (id : Id)
  /-- A branch or merge instruction names something other than a block of its function. -/
  | badTarget (function block target : Id)
  | branchToEntry (function block : Id)
  | mergeNotLast (function block : Id)
  | badMerge (function block : Id) (merge terminator : Opcode)
  | latePhi (function block : Id)
  | variableStorage (id : Id) (inFunction : Bool)
  | lateDeclaration (function : Id)
  | entryPointNotFunction (id : Id)
  | semanticExtInst (set : Id)
  deriving DecidableEq, Repr, Inhabited

instance : ToString ValidateError where
  toString
    | .badVersion w => s!"version word {w} is not a SPIR-V version up to {specMajor}.{specMinor}"
    | .inst n e => s!"instruction {n}: {e}"
    | .missingMemoryModel => "OpMemoryModel is missing"
    | .misplaced o e => s!"{o} is out of place: expected {e}"
    | .unexpectedEnd e => s!"module ends early: expected {e}"
    | .idOutOfBounds o i b => s!"{o} uses id {i}, outside 1..{b - 1}"
    | .duplicateId i => s!"id {i} is defined twice"
    | .undefinedId o i => s!"{o} uses id {i}, which nothing defines"
    | .badTarget f b t => s!"function {f}, block {b}: target {t} is not a block of the function"
    | .branchToEntry f b => s!"function {f}, block {b}: branch to the entry block"
    | .mergeNotLast f b => s!"function {f}, block {b}: merge instruction not directly before the terminator"
    | .badMerge f b m t => s!"function {f}, block {b}: {m} cannot precede {t}"
    | .latePhi f b => s!"function {f}, block {b}: OpPhi after another instruction"
    | .variableStorage i true => s!"variable {i} is in a function but not of storage class Function"
    | .variableStorage i false => s!"global variable {i} has storage class Function"
    | .lateDeclaration f => s!"function {f} has no body but follows a function definition"
    | .entryPointNotFunction i => s!"entry point {i} is not a function"
    | .semanticExtInst s => s!"instruction of set {s} outside a function is neither non-semantic nor debug info"

/-! ## Splitting -/

theorem length_dropWhile_le {α} (p : α → Bool) (l : List α) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_sublist p).length_le

/-- Split off blocks up to and including `OpFunctionEnd`. Returns the blocks, the debug lines before
the end, the end itself, and the rest. -/
def splitBlocks (is : List Inst) (acc : Array BasicBlock) :
    Except ValidateError (Array BasicBlock × List Inst × Inst × List Inst) :=
  match h : is.dropWhile (isLine ·.op) with
  | [] => .error (.unexpectedEnd "OpLabel or OpFunctionEnd")
  | i :: rest =>
    if i.op = .OpFunctionEnd then .ok (acc, is.takeWhile (isLine ·.op), i, rest)
    else if i.op = .OpLabel then
      let inBody := fun j : Inst => !isTerminator j.op && !isBoundary j.op && !isModuleOnly j.op
      match h' : rest.dropWhile inBody with
      | [] => .error (.unexpectedEnd "a block terminator")
      | t :: rest' =>
        if isTerminator t.op then
          splitBlocks rest' (acc.push ⟨is.takeWhile (isLine ·.op), i, rest.takeWhile inBody, t⟩)
        else .error (.misplaced t.op "a block terminator")
    else .error (.misplaced i.op "OpLabel or OpFunctionEnd")
termination_by is.length
decreasing_by
  have h1 := length_dropWhile_le (isLine ·.op) is
  have h2 := length_dropWhile_le inBody rest
  rw [h] at h1
  rw [h'] at h2
  simp at h1 h2
  omega

theorem splitBlocks_flatten {is : List Inst} {acc out : Array BasicBlock} {tail rest : List Inst}
    {footer : Inst} (h : splitBlocks is acc = .ok (out, tail, footer, rest)) :
    out.toList.flatMap (·.flatten) ++ (tail ++ footer :: rest) =
      acc.toList.flatMap (·.flatten) ++ is := by
  fun_induction splitBlocks is acc with
  | case1 | case3 | case5 | case6 => simp at h
  | case2 is acc i r hd hend =>
    cases h
    conv => rhs; rw [← List.takeWhile_append_dropWhile (p := fun j : Inst => isLine j.op) (l := is), hd]
  | case4 is acc i r hd hend hlabel inBody t r' hd' hterm ih =>
    rw [ih h]
    conv => rhs; rw [← List.takeWhile_append_dropWhile (p := fun j : Inst => isLine j.op) (l := is), hd,
      ← List.takeWhile_append_dropWhile (p := inBody) (l := r), hd']
    simp [BasicBlock.flatten]

/-- What may stand between functions. -/
def betweenFunctions (i : Inst) : Bool := isLine i.op || isExtInst i.op

def inParams (i : Inst) : Bool := i.op == .OpFunctionParameter || isLine i.op

/-- Split into functions; returns them and what follows the last one. -/
def splitFunctions (is : List Inst) (acc : Array Function) :
    Except ValidateError (Array Function × List Inst) :=
  match hd : is.dropWhile betweenFunctions with
  | [] => .ok (acc, is)
  | i :: rest =>
    if i.op = .OpFunction then
      match hb : splitBlocks (rest.dropWhile inParams) #[] with
      | .error e => .error e
      | .ok (blocks, tail, footer, rest') =>
        splitFunctions rest' (acc.push
          ⟨is.takeWhile betweenFunctions, i, rest.takeWhile inParams, blocks.toList, tail, footer⟩)
    else .error (.misplaced i.op "OpFunction")
termination_by is.length
decreasing_by
  have h1 := length_dropWhile_le betweenFunctions is
  have h2 := length_dropWhile_le inParams rest
  have h3 := congrArg List.length (splitBlocks_flatten hb)
  rw [hd] at h1
  simp at h1 h3
  omega

theorem splitFunctions_flatten {is trailing : List Inst} {acc out : Array Function}
    (h : splitFunctions is acc = .ok (out, trailing)) :
    out.toList.flatMap (·.flatten) ++ trailing = acc.toList.flatMap (·.flatten) ++ is := by
  fun_induction splitFunctions is acc with
  | case1 => cases h; rfl
  | case2 | case4 => simp at h
  | case3 is acc i r hd hop blocks tail footer r' hb ih =>
    have hs := splitBlocks_flatten hb
    rw [ih h]
    conv => rhs; rw [← List.takeWhile_append_dropWhile (p := betweenFunctions) (l := is), hd,
      ← List.takeWhile_append_dropWhile (p := inParams) (l := r)]
    simp only [List.flatMap_nil, List.nil_append] at hs
    rw [← hs]
    simp [Function.flatten]

/-- Take the longest prefix satisfying `p`. -/
def section_ (p : Opcode → Bool) (is : List Inst) : List Inst × List Inst :=
  (is.takeWhile (p ·.op), is.dropWhile (p ·.op))

theorem section_append (p : Opcode → Bool) (is : List Inst) :
    (section_ p is).1 ++ (section_ p is).2 = is := List.takeWhile_append_dropWhile

def splitModule (header : RawHeader) (is : List Inst) : Except ValidateError ModuleView :=
  let caps := section_ isCapability is
  let exts := section_ isExtension caps.2
  let imports := section_ (· == .OpExtInstImport) exts.2
  match imports.2 with
  | [] => .error .missingMemoryModel
  | mm :: rest =>
    if mm.op ≠ .OpMemoryModel then .error (.misplaced mm.op "OpMemoryModel")
    else
      let entries := section_ isEntryPoint rest
      let modes := section_ isExecutionMode entries.2
      let sources := section_ isSource modes.2
      let names := section_ isName sources.2
      let processed := section_ (· == .OpModuleProcessed) names.2
      let annotations := section_ isAnnotation processed.2
      let globals := section_ isGlobal annotations.2
      match splitFunctions globals.2 #[] with
      | .error e => .error e
      | .ok (functions, trailing) =>
        .ok ⟨header, caps.1, exts.1, imports.1, mm, entries.1, modes.1, sources.1, names.1,
          processed.1, annotations.1, globals.1, functions.toList, trailing⟩

/-- The sections partition the stream: nothing is dropped, duplicated or reordered. -/
theorem splitModule_flatten {header : RawHeader} {is : List Inst} {v : ModuleView}
    (h : splitModule header is = .ok v) : v.flatten = is ∧ v.header = header := by
  unfold splitModule at h
  simp only at h
  split at h
  · simp at h
  rename_i mm rest hmm
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i functions trailing hf
  cases h
  have hfl := splitFunctions_flatten hf
  simp only [List.flatMap_nil, List.nil_append] at hfl
  refine ⟨?_, rfl⟩
  simp only [ModuleView.flatten, hfl, section_append]
  rw [← hmm]
  simp only [section_append]

/-! ## Checks -/

/-- Run `f` on every element and report the first failure. -/
def checkAll {α ε} (f : α → Except ε Unit) : List α → Except ε Unit
  | [] => .ok ()
  | x :: xs => match f x with
    | .error e => .error e
    | .ok () => checkAll f xs

theorem checkAll_ok {α ε} {f : α → Except ε Unit} {xs : List α} (h : checkAll f xs = .ok ()) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [checkAll] at h
    split at h
    · simp at h
    rename_i hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact ih h y hy

/-- `.error e` unless `p`. -/
def require (p : Prop) [Decidable p] (e : ValidateError) : Except ValidateError Unit :=
  if p then .ok () else .error e

@[simp] theorem require_ok {p : Prop} [Decidable p] {e : ValidateError} :
    require p e = .ok () ↔ p := by
  unfold require; split <;> simp_all

/-- Collect definitions, refusing a repeated id. -/
def collectIds (ids : List Id) (seen : Std.HashSet Id) : Except ValidateError (Std.HashSet Id) :=
  match ids with
  | [] => .ok seen
  | i :: ids => if i ∈ seen then .error (.duplicateId i) else collectIds ids (seen.insert i)

theorem collectIds_ok {ids : List Id} {seen out : Std.HashSet Id} (h : collectIds ids seen = .ok out) :
    ids.Nodup ∧ (∀ i ∈ ids, i ∉ seen) ∧ ∀ i, i ∈ out ↔ i ∈ seen ∨ i ∈ ids := by
  induction ids generalizing seen with
  | nil => simp only [collectIds, Except.ok.injEq] at h; subst h; simp
  | cons j ids ih =>
    simp only [collectIds] at h
    split at h
    · simp at h
    rename_i hj
    obtain ⟨hn, hs, hm⟩ := ih h
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at hs hm
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => (hs j hmem).1 rfl, hn⟩, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hj
      · exact (hs i hi).2
    · intro i
      rw [hm, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h) <;> simp_all
      · rintro (h | rfl | h) <;> simp_all

/-- Ids of one instruction are in range, and those it uses are defined somewhere in the module. -/
def checkInstIds (bound : Id) (defined : Std.HashSet Id) (i : Inst) : Except ValidateError Unit :=
  match checkAll (fun x => require (0 < x ∧ x < bound) (.idOutOfBounds i.op x bound))
      (i.resultId?.toList ++ i.usedIds) with
  | .error e => .error e
  | .ok () => checkAll (fun x => require (x ∈ defined) (.undefinedId i.op x)) i.usedIds

/-- What `checkIds` establishes. -/
structure IdsOk (bound : Id) (is : List Inst) : Prop where
  unique  : (is.filterMap (·.resultId?)).Nodup
  bounded : ∀ i ∈ is, ∀ x, (i.resultId? = some x ∨ x ∈ i.usedIds) → 0 < x ∧ x < bound
  defined : ∀ i ∈ is, ∀ x ∈ i.usedIds, x ∈ is.filterMap (·.resultId?)

def checkIds (bound : Id) (is : List Inst) : Except ValidateError Unit :=
  match collectIds (is.filterMap (·.resultId?)) {} with
  | .error e => .error e
  | .ok defined => checkAll (checkInstIds bound defined) is

theorem checkIds_ok {bound : Id} {is : List Inst} (h : checkIds bound is = .ok ()) :
    IdsOk bound is := by
  unfold checkIds at h
  split at h
  · simp at h
  rename_i defined hdef
  obtain ⟨hn, -, hm⟩ := collectIds_ok hdef
  have hall : ∀ i ∈ is,
      (∀ x ∈ i.resultId?.toList ++ i.usedIds, 0 < x ∧ x < bound) ∧ ∀ x ∈ i.usedIds, x ∈ defined := by
    intro i hi
    have := checkAll_ok h i hi
    unfold checkInstIds at this
    split at this
    · simp at this
    rename_i hb
    exact ⟨fun x hx => require_ok.mp (checkAll_ok hb x hx),
      fun x hx => require_ok.mp (checkAll_ok this x hx)⟩
  refine ⟨hn, ?_, ?_⟩
  · intro i hi x hx
    refine (hall i hi).1 x ?_
    rcases hx with hx | hx
    · simp [hx]
    · simp [hx]
  · intro i hi x hx
    simpa using (hm x).mp ((hall i hi).2 x hx)

/-- Merge instructions pair with specific terminators. -/
def mergeFits (merge terminator : Opcode) : Bool :=
  match merge, terminator with
  | .OpSelectionMerge, .OpBranchConditional | .OpSelectionMerge, .OpSwitch
  | .OpLoopMerge, .OpBranch | .OpLoopMerge, .OpBranchConditional => true
  | _, _ => false

/-- What `checkBlock` establishes, for a block of a function with the given labels. -/
structure BlockOk (entry : Id) (labels : List Id) (b : BasicBlock) : Prop where
  /-- Branch, merge and continue targets are blocks of the same function. -/
  targets   : ∀ t ∈ b.successors ++ b.mergeTargets, t ∈ labels
  /-- The entry block has no predecessor. -/
  entry     : entry ∉ b.successors
  /-- Only the last instruction before the terminator may be a merge instruction. -/
  mergeLast : ∀ i ∈ b.body.dropLast, isMerge i.op = false
  mergeFits : ∀ m, b.merge? = some m → mergeFits m.op b.terminator.op = true
  /-- `OpPhi`s come first, debug lines aside. -/
  phiFirst  : ∀ i ∈ b.body.dropWhile (fun j => j.op == .OpPhi || isLine j.op), i.op ≠ .OpPhi

def checkBlock (f entry : Id) (labels : Std.HashSet Id) (b : BasicBlock) :
    Except ValidateError Unit := do
  checkAll (fun t => require (t ∈ labels) (.badTarget f b.id t)) (b.successors ++ b.mergeTargets)
  require (entry ∉ b.successors) (.branchToEntry f b.id)
  checkAll (fun i => require (isMerge i.op = false) (.mergeNotLast f b.id)) b.body.dropLast
  checkAll (fun m => require (mergeFits m.op b.terminator.op = true)
    (.badMerge f b.id m.op b.terminator.op)) b.merge?.toList
  checkAll (fun i => require (i.op ≠ .OpPhi) (.latePhi f b.id))
    (b.body.dropWhile fun j => j.op == .OpPhi || isLine j.op)

/-- Sequencing succeeds when both parts do. -/
theorem seq_ok {ε} {a b : Except ε Unit} : (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a <;> simp [bind, Except.bind]

theorem checkBlock_ok {f entry : Id} {labels : List Id} {b : BasicBlock}
    (h : checkBlock f entry (.ofList labels) b = .ok ()) : BlockOk entry labels b := by
  simp only [checkBlock, seq_ok] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, require_ok.mp h2, ?_, ?_, ?_⟩
  · intro t ht
    simpa using require_ok.mp (checkAll_ok h1 t ht)
  · exact fun i hi => require_ok.mp (checkAll_ok h3 i hi)
  · exact fun m hm => require_ok.mp (checkAll_ok h4 m (by simp [hm]))
  · exact fun i hi => require_ok.mp (checkAll_ok h5 i hi)

def checkFunction (f : Function) : Except ValidateError Unit :=
  let labels := Std.HashSet.ofList f.labels
  checkAll (checkBlock f.id (f.labels.headD 0) labels) f.blocks

/-- Storage class of a variable instruction. -/
def Inst.storageClass? (i : Inst) : Option Core.StorageClass :=
  (i.firstOfKind? .StorageClass).map .ofWord

def checkVariable (inFunction : Bool) (i : Inst) : Except ValidateError Unit :=
  require (isVariable i.op = true → (i.storageClass? = some .function ↔ inFunction = true))
    (.variableStorage (i.resultId?.getD 0) inFunction)

/-- Variables in blocks have storage class `Function`, and no others do. -/
def checkVariables (v : ModuleView) : Except ValidateError Unit := do
  checkAll (checkVariable false) v.globals
  checkAll (fun f => checkAll (fun b => checkAll (checkVariable true) b.body) f.blocks) v.functions

/-- Declarations come before definitions (§2.4). -/
def checkDeclarations (fs : List Function) : Except ValidateError Unit :=
  checkAll (fun f => require (f.blocks ≠ []) (.lateDeclaration f.id))
    (fs.dropWhile (·.blocks.isEmpty))

instance (f : Function) : Decidable (f.blocks ≠ []) :=
  match f.blocks with
  | [] => .isFalse (by simp)
  | _ :: _ => .isTrue (by simp)

def checkEntryPoints (v : ModuleView) : Except ValidateError Unit :=
  let functions := v.functions.map (·.id)
  checkAll (fun i => match i.firstOfKind? .IdRef with
      | some x => require (x ∈ functions) (.entryPointNotFunction x)
      | none => .ok ())
    (v.entryPoints.filter (·.op == .OpEntryPoint))

/-- Sets whose instructions may stand outside functions. -/
def isDebugSet (name : String) : Bool :=
  name.startsWith "NonSemantic." || name.endsWith "DebugInfo" || name.startsWith "OpenCL.DebugInfo"

/-- Extended instructions outside functions come from non-semantic or debug-info sets. -/
def checkExtInsts (v : ModuleView) : Except ValidateError Unit :=
  let sets := v.extInstImports.filterMap fun i =>
    if (i.string?.map isDebugSet).getD false then i.resultId? else none
  checkAll (fun i => match i.argIds.head? with
      | some s => require (s ∈ sets) (.semanticExtInst s)
      | none => .ok ())
    ((v.globals ++ (v.functions.flatMap (·.lead) ++ v.trailing)).filter (isExtInst ·.op))

/-- `0x00MMmm00` with version at least 1.0 and at most the version of the grammar. -/
def checkVersion (w : UInt32) : Except ValidateError Unit :=
  require (w &&& 0xff0000ff = 0 ∧ (w >>> 16).toNat = specMajor ∧ ((w >>> 8) &&& 0xff).toNat ≤ specMinor)
    (.badVersion w)

def checkView (v : ModuleView) : Except ValidateError Unit := do
  checkVersion v.header.version
  checkIds v.header.bound v.flatten
  checkAll checkFunction v.functions
  checkVariables v
  checkDeclarations v.functions
  checkEntryPoints v
  checkExtInsts v

def validate (m : RawModule) : Except ValidateError ModuleView :=
  match typeInsts m.insts with
  | .error (n, e) => .error (.inst n e)
  | .ok is =>
    match splitModule m.header is.toList with
    | .error e => .error e
    | .ok v => match checkView v with
      | .error e => .error e
      | .ok () => .ok v

/-- What `validate` establishes about the view `v` of a module `m`. -/
structure ValidView (m : RawModule) (v : ModuleView) : Prop where
  header   : v.header = m.header
  /-- The sections, in order, are the module's instructions. -/
  lossless : v.flatten.map (·.raw) = m.insts.toList
  /-- Opcodes and operands are readings of the raw words. -/
  faithful : ∀ i ∈ v.flatten, i.Faithful
  ids      : IdsOk m.header.bound v.flatten
  blocks   : ∀ f ∈ v.functions, ∀ b ∈ f.blocks, BlockOk (f.labels.headD 0) f.labels b

theorem validate_sound {m : RawModule} {v : ModuleView} (h : validate m = .ok v) : ValidView m v := by
  unfold validate at h
  split at h
  · simp at h
  rename_i is his
  split at h
  · simp at h
  rename_i v' hv
  split at h
  · simp at h
  rename_i hc
  cases h
  obtain ⟨hraw, hfaith⟩ := typeInsts_sound his
  obtain ⟨hflat, hheader⟩ := splitModule_flatten hv
  simp only [checkView, seq_ok] at hc
  obtain ⟨-, hids, hfun, -⟩ := hc
  refine ⟨hheader, by rw [hflat, hraw], ?_, hheader ▸ checkIds_ok hids, ?_⟩
  · intro i hi
    rw [hflat] at hi
    exact hfaith i (by simpa using hi)
  · intro f hf b hb
    exact checkBlock_ok (checkAll_ok (checkAll_ok hfun f hf) b hb)

#leanspv_verify_axioms splitModule_flatten
#leanspv_verify_axioms checkIds_ok
#leanspv_verify_axioms validate_sound

end LeanSpv.Binary
