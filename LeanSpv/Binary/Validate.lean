import LeanSpv.Binary.Operands
import LeanSpv.Grammar.Capabilities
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

/-- Capabilities named by `OpCapability`. -/
def declaredCaps (v : ModuleView) : List Capability :=
  v.capabilities.filterMap fun i => (i.firstOfKind? .Capability).bind Capability.ofWord?

/-- Capabilities declared directly or by implication (`Capability.mem_closure`). -/
def declaredCapsClosure (v : ModuleView) : List Capability := Capability.closure v.declaredCaps

/-- Names of the declared extensions. -/
def extensionNames (v : ModuleView) : List String := v.extensions.filterMap (·.string?)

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
  /-- The id that fixes the width of a literal is defined only after the literal. -/
  | lateWidth (op : Opcode) (id : Id)
  /-- None of the capabilities that enable the instruction or operand is declared. -/
  | missingCapability (op : Opcode) (operand : Option (OperandKind × UInt32)) (oneOf : List Capability)
  /-- No declared capability allows a numeric type of this width. -/
  | badWidth (op : Opcode) (width : UInt32) (oneOf : List Capability)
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
    | .lateWidth o i => s!"{o} has literals whose width depends on id {i}, which is not defined before it"
    | .missingCapability o none cs => s!"{o} needs one of the capabilities {cs}"
    | .missingCapability o (some (k, w)) cs => s!"{o} with {k} {w} needs one of the capabilities {cs}"
    | .badWidth o w [] => s!"{o} cannot have width {w}"
    | .badWidth o w cs => s!"{o} of width {w} needs one of the capabilities {cs}"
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

/-- What `checkWidthOrder` establishes: the id that fixes the width of a literal is defined earlier.
A reader that goes through the file once depends on it, and the block order rule of §2.16.1 (blocks
appear before all blocks they dominate) gives it for the selector of every valid `OpSwitch`. -/
def WidthOrder (is : List Inst) : Prop :=
  ∀ before i after, is = before ++ i :: after → ∀ x, i.widthId? = some x →
    x ∈ before.filterMap (·.resultId?)

def checkWidthOrder (is : List Inst) (seen : Std.HashSet Id) : Except ValidateError Unit :=
  match is with
  | [] => .ok ()
  | i :: is =>
    match i.widthId?.filter (· ∉ seen) with
    | some x => .error (.lateWidth i.op x)
    | none => checkWidthOrder is (i.resultId?.elim seen seen.insert)

theorem checkWidthOrder_ok {is : List Inst} {seen : Std.HashSet Id}
    (h : checkWidthOrder is seen = .ok ()) : ∀ before i after, is = before ++ i :: after →
      ∀ x, i.widthId? = some x → x ∈ seen ∨ x ∈ before.filterMap (·.resultId?) := by
  induction is generalizing seen with
  | nil => intro before i after h; simp at h
  | cons j is ih =>
    simp only [checkWidthOrder] at h
    split at h
    · simp at h
    rename_i hj
    intro before i after heq x hx
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rw [← heq.1] at hx
      rw [hx] at hj
      left
      simpa [Option.filter] using hj
    | cons k before =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases ih h before i after heq.2 x hx with hs | hs
      · rw [heq.1] at hs
        cases hk : k.resultId? with
        | none => rw [hk] at hs; exact .inl hs
        | some y =>
          rw [hk] at hs
          simp only [Option.elim, Std.HashSet.mem_insert, beq_iff_eq] at hs
          rcases hs with rfl | hs
          · right; simp [hk]
          · exact .inl hs
      · right
        rw [List.filterMap_cons]
        split
        · exact hs
        · exact List.mem_cons_of_mem _ hs

/-! ### Capabilities -/

/-- What a module enables: its declared capabilities, with implications, and its extensions. -/
structure Enabling where
  caps : List Capability
  exts : List String

def ModuleView.enabling (v : ModuleView) : Enabling := ⟨v.declaredCapsClosure, v.extensionNames⟩

/-- One of `oneOf` is declared; an empty list asks for nothing. -/
def Enabling.HasOneOf (e : Enabling) (oneOf : List Capability) : Prop :=
  oneOf = [] ∨ ∃ c ∈ oneOf, c ∈ e.caps

instance (e : Enabling) (oneOf : List Capability) : Decidable (e.HasOneOf oneOf) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- `SPV_AMD_shader_ballot` enables the instructions it introduces without a capability. -/
def Enabling.exemptOp (e : Enabling) (o : Opcode) : Bool :=
  o.extensions.contains "SPV_AMD_shader_ballot" && e.exts.contains "SPV_AMD_shader_ballot"

/-- Operands that need no capability although the grammar lists some: a decoration may mention the
builtins `PointSize`, `ClipDistance` and `CullDistance` freely (only using such a variable needs the
capability), and `SPV_AMD_shader_ballot` brings the group operations it uses. -/
def Enabling.exemptOperand (e : Enabling) (o : Operand) : Bool :=
  match o.kind, o.words with
  | .BuiltIn, w :: _ =>
    [BuiltIn.PointSize, .ClipDistance, .CullDistance].any (·.toWord == w)
  | .GroupOperation, w :: _ => decide (w ≤ 2) && e.exts.contains "SPV_AMD_shader_ballot"
  | _, _ => false

/-- Capabilities any one of which allows an integer type of this width; `none` if nothing does. The
storage capabilities allow the types they store. -/
def intWidthCaps (width : UInt32) : Option (List Capability) :=
  if width = 32 then some []
  else if width = 0 then none
  else if width = 8 then some [.Int8, .StorageBuffer8BitAccess, .UniformAndStorageBuffer8BitAccess,
    .StoragePushConstant8, .WorkgroupMemoryExplicitLayout8BitAccessKHR]
  else if width = 16 then some [.Int16, .StorageBuffer16BitAccess, .UniformAndStorageBuffer16BitAccess,
    .StoragePushConstant16, .StorageInputOutput16, .WorkgroupMemoryExplicitLayout16BitAccessKHR]
  else if width = 64 then some [.Int64]
  else if width = 4 then some [.Int4TypeINTEL, .ArbitraryPrecisionIntegersALTERA]
  else some [.ArbitraryPrecisionIntegersALTERA]

/-- The same for floating-point types without an explicit encoding. (An encoding is an operand with
its own capability.) -/
def floatWidthCaps (width : UInt32) : Option (List Capability) :=
  if width = 32 then some []
  else if width = 16 then some [.Float16, .Float16Buffer, .StorageBuffer16BitAccess,
    .UniformAndStorageBuffer16BitAccess, .StoragePushConstant16, .StorageInputOutput16,
    .WorkgroupMemoryExplicitLayout16BitAccessKHR]
  else if width = 64 then some [.Float64]
  else none

def Enabling.halfFloatExtension (e : Enabling) : Bool :=
  e.exts.contains "SPV_AMD_gpu_shader_half_float" ||
    e.exts.contains "SPV_AMD_gpu_shader_half_float_fetch"

/-- The declared capabilities allow the numeric type that `i` declares, if it declares one. -/
def Enabling.WidthOk (e : Enabling) (i : Inst) : Prop :=
  match i.op, i.raw.operands[1]? with
  | .OpTypeInt, some width => ∃ cs, intWidthCaps width = some cs ∧ e.HasOneOf cs
  | .OpTypeFloat, some width =>
    2 < i.raw.operands.size ∨ (width = 16 ∧ e.halfFloatExtension = true) ∨
      ∃ cs, floatWidthCaps width = some cs ∧ e.HasOneOf cs
  | _, _ => True

instance (e : Enabling) (o : Option (List Capability)) :
    Decidable (∃ cs, o = some cs ∧ e.HasOneOf cs) :=
  match o with
  | none => .isFalse (by simp)
  | some cs => decidable_of_iff (e.HasOneOf cs) (by simp)

instance (e : Enabling) (i : Inst) : Decidable (e.WidthOk i) := by
  unfold Enabling.WidthOk; split <;> infer_instance

/-- The module enables the instruction, each of its operands and the type it declares. -/
structure CapabilitiesOk (e : Enabling) (i : Inst) : Prop where
  op       : e.exemptOp i.op = true ∨ i.op.capabilities = [] ∨ ∃ c ∈ i.op.capabilities, c ∈ e.caps
  operands : ∀ o ∈ i.operands.toList, e.exemptOperand o = true ∨ ∀ oneOf ∈ o.capabilities, e.HasOneOf oneOf
  width    : e.WidthOk i

def badWidthError (i : Inst) : ValidateError :=
  let width := (i.raw.operands[1]?).getD 0
  .badWidth i.op width
    (((if i.op = .OpTypeInt then intWidthCaps else floatWidthCaps) width).getD [])

def checkCapabilities (e : Enabling) (i : Inst) : Except ValidateError Unit := do
  require (e.exemptOp i.op = true ∨ e.HasOneOf i.op.capabilities)
    (.missingCapability i.op none i.op.capabilities)
  checkAll (fun o => if e.exemptOperand o then .ok () else
      checkAll (fun cs => require (e.HasOneOf cs)
        (.missingCapability i.op (some (o.kind, o.words.headD 0)) cs)) o.capabilities)
    i.operands.toList
  require (e.WidthOk i) (badWidthError i)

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

theorem checkCapabilities_ok {e : Enabling} {i : Inst} (h : checkCapabilities e i = .ok ()) :
    CapabilitiesOk e i := by
  simp only [checkCapabilities, seq_ok] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨require_ok.mp h1, ?_, require_ok.mp h3⟩
  intro o ho
  have := checkAll_ok h2 o ho
  simp only at this
  split at this
  · exact .inl ‹_›
  · exact .inr fun cs hcs => require_ok.mp (checkAll_ok this cs hcs)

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
  checkWidthOrder v.flatten {}
  checkAll checkFunction v.functions
  checkAll (checkCapabilities v.enabling) v.flatten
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
  widths   : WidthOrder v.flatten
  blocks   : ∀ f ∈ v.functions, ∀ b ∈ f.blocks, BlockOk (f.labels.headD 0) f.labels b
  /-- Every instruction, operand and numeric type is enabled by the declared capabilities. -/
  capabilities : ∀ i ∈ v.flatten, CapabilitiesOk v.enabling i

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
  obtain ⟨-, hids, hwidth, hfun, hcaps, -⟩ := hc
  refine ⟨hheader, by rw [hflat, hraw], ?_, hheader ▸ checkIds_ok hids, ?_, ?_,
    fun i hi => checkCapabilities_ok (checkAll_ok hcaps i hi)⟩
  · intro i hi
    rw [hflat] at hi
    exact hfaith i (by simpa using hi)
  · intro before i after heq x hx
    simpa using checkWidthOrder_ok hwidth before i after heq x hx
  · intro f hf b hb
    exact checkBlock_ok (checkAll_ok (checkAll_ok hfun f hf) b hb)

#leanspv_verify_axioms splitModule_flatten
#leanspv_verify_axioms checkIds_ok
#leanspv_verify_axioms validate_sound

end LeanSpv.Binary
