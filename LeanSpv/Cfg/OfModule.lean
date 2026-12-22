import LeanSpv.Binary.Validate
import LeanSpv.Cfg.StructuredCfg

/-!
# Control-flow graphs of decoded modules (`LeanSpv.Cfg.OfModule`)

From the basic blocks `LeanSpv.Binary.validate` recovers to the CFGs `checkStructuredCfg` judges.
SPIR-V imposes the structured rules on modules that declare the `Shader` capability.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Binary

/-- `(variable, parent)` pairs of an `OpPhi`. -/
def pairUp : List Id → List (Id × Id)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

/-- First words of the literal operands: the case selectors of an `OpSwitch` (the low word of a
64-bit selector). -/
def literalWords (i : Inst) : List UInt32 :=
  i.operands.toList.filterMap fun o => if o.kind.category = .Id then none else o.words.head?

def mergeOfInst (i : Inst) : MergeAnn := match i.op, i.argIds with
  | .OpSelectionMerge, m :: _ => .selectionMerge m
  | .OpLoopMerge, m :: c :: _ => .loopMerge m c
  | _, _ => .none

/-- Terminators other than branches and `OpUnreachable` all end the invocation. -/
def termOfInst (i : Inst) : Term := match i.op, i.argIds with
  | .OpBranch, t :: _ => .branch t
  | .OpBranchConditional, c :: t :: f :: _ => .branchCond c t f
  | .OpSwitch, s :: d :: cs => .switch s d ((literalWords i).zip cs)
  | .OpUnreachable, _ => .unreachable
  | _, _ => .return_

def ofBasicBlock (b : BasicBlock) : Block Inst where
  label := b.id
  merge := (b.merge?.map mergeOfInst).getD .none
  phis  := (b.body.filter (·.op == .OpPhi)).map fun i => ⟨(i.resultId?).getD 0, pairUp i.argIds⟩
  body  := b.body.filter fun i => !(i.op == .OpPhi || isMerge i.op)
  term  := termOfInst b.terminator

def ofFunction (f : Function) : Fn Inst := ⟨f.blocks.map ofBasicBlock⟩

/-- Every function with a body has a structured CFG. -/
def checkModuleCfg (v : ModuleView) : Bool :=
  v.functions.all fun f => f.blocks.isEmpty || checkStructuredCfg (ofFunction f)

theorem checkModuleCfg_sound {v : ModuleView} (h : checkModuleCfg v = true) :
    ∀ f ∈ v.functions, f.blocks ≠ [] → StructurallyValid (ofFunction f) := by
  intro f hf hne
  have := List.all_eq_true.mp h f hf
  simp only [Bool.or_eq_true, List.isEmpty_iff, hne, false_or] at this
  exact checkStructuredCfg_sound _ this

#leanspv_verify_axioms checkModuleCfg_sound

end LeanSpv.Cfg
