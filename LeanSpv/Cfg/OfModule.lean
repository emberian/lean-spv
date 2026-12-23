import LeanSpv.Binary.Validate
import LeanSpv.Cfg.FastSound

/-!
# Control-flow graphs of decoded modules (`LeanSpv.Cfg.OfModule`)

From the basic blocks `LeanSpv.Binary.validate` recovers to the CFGs `checkStructuredCfgFast` judges.
SPIR-V imposes the structured rules on modules that declare the `Shader` capability.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Binary

/-- `(variable, parent)` pairs of an `OpPhi`. -/
def pairUp : List Id → List (Id × Id)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

/-- A literal of one or two words, low-order word first. -/
def literalValue : List UInt32 → Option UInt64
  | [lo] => some lo.toUInt64
  | [lo, hi] => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32))
  | _ => none

/-- The case selectors of an `OpSwitch`. -/
def caseLiterals (i : Inst) : List UInt64 :=
  i.operands.toList.filterMap fun o =>
    if o.kind.category = .Id then none else literalValue o.words

def mergeOfInst (i : Inst) : MergeAnn := match i.op, i.argIds with
  | .OpSelectionMerge, m :: _ => .selectionMerge m
  | .OpLoopMerge, m :: c :: _ => .loopMerge m c
  | _, _ => .none

/-- Terminators not listed all end the invocation. -/
def termOfInst (i : Inst) : Term := match i.op, i.argIds with
  | .OpBranch, t :: _ => .branch t
  | .OpBranchConditional, c :: t :: f :: _ => .branchCond c t f
  | .OpSwitch, s :: d :: cs => .switch s d ((caseLiterals i).zip cs)
  | .OpReturnValue, v :: _ => .returnVal v
  | .OpUnreachable, _ => .unreachable
  | _, _ => .return_

def ofBasicBlock (b : BasicBlock) : Block Inst where
  label := b.id
  merge := (b.merge?.map mergeOfInst).getD .none
  phis  := (b.body.filter (onOp (· == .OpPhi))).map fun i => ⟨(i.resultId?).getD 0, pairUp i.argIds⟩
  body  := b.body.filter (onOp fun o => !(o == .OpPhi || isMerge o))
  term  := termOfInst b.terminator

def ofFunction (f : Function) : Fn Inst := ⟨f.blocks.map ofBasicBlock⟩

/-- Every function with a body has a structured CFG. -/
def checkModuleCfg (v : ModuleView) : Bool :=
  v.functions.all fun f => f.blocks.isEmpty || checkStructuredCfgFast (ofFunction f)

theorem checkModuleCfg_sound {v : ModuleView} (h : checkModuleCfg v = true) :
    ∀ f ∈ v.functions, f.blocks ≠ [] → StructurallyValid (ofFunction f) := by
  intro f hf hne
  have := List.all_eq_true.mp h f hf
  simp only [Bool.or_eq_true, List.isEmpty_iff, hne, false_or] at this
  exact checkStructuredCfgFast_sound _ this

#leanspv_verify_axioms checkModuleCfg_sound

end LeanSpv.Cfg
