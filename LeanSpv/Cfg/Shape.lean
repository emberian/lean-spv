import LeanSpv.Cfg.StructuredCfg

/-!
# Structured control flow depends on the shape of the graph only (`LeanSpv.Cfg.Shape`)

`checkStructuredCfg` reads labels, merge annotations, phis and branch targets. A translation that
keeps those, block by block, keeps the verdict, whatever it does to the bodies and conditions.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core (Id)

variable {ι κ : Type}

/-- Terminators with the same targets; the condition or selector may differ. -/
def Term.SameShape : Term → Term → Prop
  | .branch t, .branch t' => t = t'
  | .branchCond _ t f, .branchCond _ t' f' => t = t' ∧ f = f'
  | .switch _ d cs, .switch _ d' cs' => d = d' ∧ cs = cs'
  | .return_, .return_ => True
  | .returnVal _, .returnVal _ => True
  | .unreachable, .unreachable => True
  | _, _ => False

structure Block.SameShape (b : Block ι) (b' : Block κ) : Prop where
  label : b.label = b'.label
  merge : b.merge = b'.merge
  phis  : b.phis = b'.phis
  term  : b.term.SameShape b'.term

inductive BlocksSameShape : List (Block ι) → List (Block κ) → Prop where
  | nil : BlocksSameShape [] []
  | cons {b : Block ι} {b' : Block κ} {bs : List (Block ι)} {bs' : List (Block κ)} :
      b.SameShape b' → BlocksSameShape bs bs' → BlocksSameShape (b :: bs) (b' :: bs')

/-- The graphs have the same blocks up to bodies and conditions. -/
def Fn.SameShape (g : Fn ι) (g' : Fn κ) : Prop := BlocksSameShape g.blocks g'.blocks

theorem Term.SameShape.succs {t t' : Term} (h : t.SameShape t') : t.succs = t'.succs := by
  cases t <;> cases t' <;> simp_all [Term.SameShape, Term.succs]

namespace Fn.SameShape

variable {g : Fn ι} {g' : Fn κ} (h : g.SameShape g')
include h

theorem length : g.blocks.length = g'.blocks.length := by
  unfold Fn.SameShape at h
  generalize g.blocks = bs at h ⊢
  generalize g'.blocks = bs' at h ⊢
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem labels : g.labels = g'.labels := by
  unfold Fn.SameShape at h
  unfold Fn.labels
  generalize g.blocks = bs at h ⊢
  generalize g'.blocks = bs' at h ⊢
  induction h with
  | nil => rfl
  | cons hb _ ih => simp [ih, hb.label]

theorem entry : g.entry = g'.entry := by
  unfold Fn.SameShape at h
  unfold Fn.entry
  generalize g.blocks = bs at h ⊢
  generalize g'.blocks = bs' at h ⊢
  cases h with
  | nil => rfl
  | cons hb _ => exact hb.label

theorem block? (l : Id) :
    (g.block? l = none ∧ g'.block? l = none) ∨
      ∃ b b', g.block? l = some b ∧ g'.block? l = some b' ∧ b.SameShape b' := by
  unfold Fn.SameShape at h
  unfold Fn.block?
  generalize g.blocks = bs at h ⊢
  generalize g'.blocks = bs' at h ⊢
  induction h with
  | nil => simp
  | @cons b b' _ _ hb _ ih =>
    simp only [List.find?_cons, ← hb.label]
    split
    · exact .inr ⟨b, b', rfl, rfl, hb⟩
    · exact ih

theorem succs : g.succs = g'.succs := by
  funext l
  unfold Fn.succs
  rcases h.block? l with ⟨h1, h2⟩ | ⟨b, b', h1, h2, hb⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact hb.term.succs

theorem mergeOf : g.mergeOf = g'.mergeOf := by
  funext l
  unfold Fn.mergeOf
  rcases h.block? l with ⟨h1, h2⟩ | ⟨b, b', h1, h2, hb⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [hb.merge]

theorem contOf : g.contOf = g'.contOf := by
  funext l
  unfold Fn.contOf
  rcases h.block? l with ⟨h1, h2⟩ | ⟨b, b', h1, h2, hb⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [hb.merge]

theorem structSucc : g.structSucc = g'.structSucc := by
  funext l; simp only [Fn.structSucc, h.succs, h.mergeOf, h.contOf]

theorem isExit : g.isExit = g'.isExit := by
  funext l; simp only [Fn.isExit, h.labels, h.succs]

theorem isSwitch : Rules.isSwitch g = Rules.isSwitch g' := by
  funext l
  unfold Rules.isSwitch
  rcases h.block? l with ⟨h1, h2⟩ | ⟨b, b', h1, h2, hb⟩
  · rw [h1, h2]
  · rw [h1, h2]
    have := hb.term
    dsimp only
    revert this
    generalize b.term = t
    generalize b'.term = t'
    cases t <;> cases t' <;> simp [Term.SameShape]

theorem fuel : DomInfo.fuel g = DomInfo.fuel g' := by simp only [DomInfo.fuel, h.length]

theorem next (t : List (Id × List Id)) : DomInfo.next g t = DomInfo.next g' t := by
  simp only [DomInfo.next, h.structSucc]

theorem exits : DomInfo.exits g = DomInfo.exits g' := by
  simp only [DomInfo.exits, h.labels, h.isExit]

theorem structPred : DomInfo.structPred g = DomInfo.structPred g' := by
  funext l; simp only [DomInfo.structPred, h.labels, h.structSucc]

theorem predTable (t : List (Id × List Id)) : DomInfo.predTable g t = DomInfo.predTable g' t := by
  simp only [DomInfo.predTable, h.labels, h.next]

theorem compute : DomInfo.compute g = DomInfo.compute g' := by
  simp only [DomInfo.compute, DomInfo.computeWith, DomInfo.adjacency, h.next, h.structSucc,
    h.labels, h.entry, h.exits, h.structPred, h.predTable, h.fuel]

theorem domCertified : DomInfo.certified g = DomInfo.certified g' := by
  simp only [DomInfo.certified, DomInfo.certifiedWith, DomInfo.adjacency, h.next, h.structSucc,
    h.labels, h.entry, h.exits, h.structPred, h.predTable, h.fuel]

theorem R (d : DomRel) : Rules.R g d = Rules.R g' d := by simp only [Rules.R, h.labels]

theorem fwdSucc (d : DomRel) : Rules.fwdSucc g d = Rules.fwdSucc g' d := by
  funext a
  simp only [Rules.fwdSucc, Rules.backEdge, Rules.isEdge, h.structSucc, h.succs]

theorem fwdTable (d : DomRel) : Cfg.fwdTable g d = Cfg.fwdTable g' d := by
  simp only [Cfg.fwdTable, h.labels, h.fwdSucc]

theorem fwdReach (d : DomRel) (t : List (Id × List Id)) :
    Cfg.fwdReach g d t = Cfg.fwdReach g' d t := by
  funext b; simp only [Cfg.fwdReach, h.fwdSucc, h.fuel]

theorem acyclicWith (d : DomRel) (t : List (Id × List Id)) :
    Cfg.acyclicWith g d t = Cfg.acyclicWith g' d t := by
  simp only [Cfg.acyclicWith, h.R, h.fwdSucc, h.fwdReach]

theorem certifiedFor (d : DomInfo) : Cfg.certifiedFor g d = Cfg.certifiedFor g' d := by
  simp only [Cfg.certifiedFor, Cfg.fwdClosedWith, h.domCertified, h.R, h.fwdSucc, h.fwdReach,
    h.fwdTable]

theorem preds : g.preds = g'.preds := by
  funext b; simp only [Fn.preds, h.labels, h.succs]

theorem wellFormed? : Cfg.wellFormed? g = Cfg.wellFormed? g' := by
  have key : ∀ (f : Block ι → Bool) (f' : Block κ → Bool),
      (∀ b b', b.SameShape b' → f b = f' b') → g.blocks.all f = g'.blocks.all f' := by
    intro f f' hf
    unfold Fn.SameShape at h
    generalize g.blocks = bs at h
    generalize g'.blocks = bs' at h
    induction h with
    | nil => rfl
    | cons hb _ ih => simp only [List.all_cons, ih, hf _ _ hb]
  have hempty : g.blocks.isEmpty = g'.blocks.isEmpty := by
    have := h.length
    cases h1 : g.blocks <;> cases h2 : g'.blocks <;> simp_all
  unfold Cfg.wellFormed?
  rw [hempty, h.labels, h.structSucc, h.preds]
  congr 1
  · congr 1
    · congr 1
      exact key _ _ fun b b' hb => by rw [hb.phis, hb.label]
    · exact key _ _ fun b b' hb => by rw [hb.merge, hb.label]
  · refine key _ _ fun b b' hb => ?_
    have := hb.term
    revert this
    cases b.term <;> cases b'.term <;> simp +contextual [Term.SameShape]

theorem mkCtx (d : DomRel) : Rules.mkCtx g d = Rules.mkCtx g' d := by
  have h1 : Rules.isLoop g = Rules.isLoop g' := by funext a; simp only [Rules.isLoop, h.contOf]
  have h2 : Rules.isHeader g = Rules.isHeader g' := by
    funext a; simp only [Rules.isHeader, h.mergeOf]
  have h3 : Rules.isSel g = Rules.isSel g' := by funext a; simp only [Rules.isSel, h1, h2]
  have h4 : Rules.cases g = Rules.cases g' := by
    funext a; simp only [Rules.cases, Rules.isMergeOf, h.succs, h.mergeOf]
  have h5 : Rules.mergeDom g d = Rules.mergeDom g' d := by
    funext a b; simp only [Rules.mergeDom, h.mergeOf]
  have h6 : Rules.loops g d = Rules.loops g' d := by simp only [Rules.loops, h.R, h1]
  have h7 : Rules.switches g d = Rules.switches g' d := by
    simp only [Rules.switches, h.R, h.isSwitch]
  have h8 : Rules.backEdge g d = Rules.backEdge g' d := by
    funext a b; simp only [Rules.backEdge, Rules.isEdge, h.succs]
  have h9 : Rules.continueConstruct g d = Rules.continueConstruct g' d := by
    funext a b; simp only [Rules.continueConstruct, Rules.isContOf, h6, h.contOf, h.R, h8]
  have h10 : Rules.loopConstruct g d = Rules.loopConstruct g' d := by
    funext a b; simp only [Rules.loopConstruct, h1, h5, h9, h.contOf]
  have h11 : Rules.selectionConstruct g d = Rules.selectionConstruct g' d := by
    funext a b; simp only [Rules.selectionConstruct, h3, h5]
  have h12 : Rules.caseConstruct g d = Rules.caseConstruct g' d := by
    funext a b; simp only [Rules.caseConstruct, h4, h5, h7]
  simp only [Rules.mkCtx, Rules.headers, Rules.conts, Rules.caseTargets, h2, h3, h4, h6, h7, h9, h10,
    h11, h12, h.R, h.contOf]

/-- Every rule reads the graph through functions that agree. -/
theorem allIn {d : DomRel} {c : Rules.Ctx} (r : Rules.AllIn g d c) : Rules.AllIn g' d c := by
  have hs := h.succs
  have hm := h.mergeOf
  have hc := h.contOf
  have hl := h.labels
  have he := h.entry
  have hw := h.isSwitch
  have h1 : Rules.isLoop g = Rules.isLoop g' := by funext a; simp only [Rules.isLoop, hc]
  have h2 : Rules.isHeader g = Rules.isHeader g' := by funext a; simp only [Rules.isHeader, hm]
  have h3 : Rules.isSel g = Rules.isSel g' := by funext a; simp only [Rules.isSel, h1, h2]
  have h4 : Rules.isEdge g = Rules.isEdge g' := by funext a b; simp only [Rules.isEdge, hs]
  have h5 : Rules.isMergeOf g = Rules.isMergeOf g' := by
    funext a b; simp only [Rules.isMergeOf, hm]
  have h6 : Rules.isContOf g = Rules.isContOf g' := by funext a b; simp only [Rules.isContOf, hc]
  have h7 : Rules.cases g = Rules.cases g' := by funext a; simp only [Rules.cases, h5, hs]
  have h8 : Rules.backEdge g d = Rules.backEdge g' d := by
    funext a b; simp only [Rules.backEdge, h4]
  have h9 : Rules.exitEdge g c = Rules.exitEdge g' c := by
    funext a b; simp only [Rules.exitEdge, h4]
  have h10 : Rules.edgesBetween g c = Rules.edgesBetween g' c := by
    funext a b; simp only [Rules.edgesBetween, hs]
  have h11 : Rules.caseBranches g c = Rules.caseBranches g' c := by
    funext a b; simp only [Rules.caseBranches, h4]
  have h12 : Rules.allowedExit g d c = Rules.allowedExit g' d c := by
    funext a b; simp only [Rules.allowedExit, h5, h6, h8]
  have h13 : Rules.caseFallthrough g c = Rules.caseFallthrough g' c := by
    funext a b; simp only [Rules.caseFallthrough, h4, h2]
  constructor
  · simpa only [Rules.UniqueMergeBlock, hm] using r.uniqueMerge
  · simpa only [Rules.HeaderBlockStrictlyStructurallyDominatesItsMergeBlock, hm] using r.headerDomMerge
  · simpa only [Rules.BackEdgesBranchToLoopHeader, hs, h8, h1] using r.backEdgesToLoop
  · simpa only [Rules.OneBackEdgeBranchingToLoopHeader, hs, h8] using r.oneBackEdge
  · simpa only [Rules.LoopHeaderStructurallyDominatesContinueTarget, hc] using r.loopDomCont
  · simpa only [Rules.ContinueTargetStructurallyDominatesBackEdge, hc, h8] using r.contDomBack
  · simpa only [Rules.BackEdgeStructurallyPostDominatesContinueTarget, hc, h8] using r.backPostDomCont
  · simpa only [Rules.ConstructContainsAnotherHeader, hm, h6] using r.containsHeader
  · simpa only [Rules.ValidBreakBlock, hm, h4] using r.validBreak
  · simpa only [Rules.ValidContinueBlock, hc, h4] using r.validContinue
  · simpa only [Rules.ValidBranchToOuterOpSwitchMerge, hm, h4] using r.validOuterSwitch
  · simpa only [Rules.InvalidBranchToOuterOpSwitchMerge, hm, h4, h7] using r.invalidOuterSwitch
  · simpa only [Rules.NobranchBetweenCaseConstructs, h7, h10] using r.noBranchBetweenCases
  · simpa only [Rules.BranchesBetweenConstructs, hs] using r.branchesBetween
  · simpa only [Rules.OpSwitchBlockDominatesAllItsCases, h7] using r.switchDomCases
  · simpa only [Rules.AtMostOneBranchToAnotherCaseConstruct, h7, h10] using r.caseOut
  · simpa only [Rules.CaseConstructBranchedToByAtMostOneOther, h7, h10] using r.caseIn
  · simpa only [Rules.OrderOfOpSwitchTargetOperands, hs, h11] using r.switchOrder
  · simpa only [Rules.EntryBlockIsNotTargeted, hl, he, h4] using r.entryNotTargeted
  · simpa only [Rules.OpLoopMergeSecondToLast, hs, hw] using r.loopMergeLast
  · simpa only [Rules.OpSelectionMergeSecondToLast, hs, hw, h3] using r.selMergeLast
  · simpa only [Rules.SwitchIsSelectionHeader, h3] using r.switchIsSel
  · simpa only [Rules.MultipleOutEdges, hs, h2, h9] using r.multipleOut
  · simpa only [Rules.ExitingTheConstruct, hs, h9, h12, h13] using r.exiting
  · simpa only [Rules.BranchToContinue, hc, h4, h8] using r.branchToCont
  · simpa only [Rules.AvoidConditionalBranchOnLoopHeader, hs, h5, h6] using r.avoidCondLoop

theorem symm : g'.SameShape g := by
  unfold Fn.SameShape at *
  generalize g.blocks = bs at h
  generalize g'.blocks = bs' at h
  induction h with
  | nil => exact .nil
  | cons hb _ ih =>
    refine .cons ⟨hb.label.symm, hb.merge.symm, hb.phis.symm, ?_⟩ ih
    have := hb.term
    revert this
    rename_i b b' _ _ _
    cases b.term <;> cases b'.term <;> simp +contextual [Term.SameShape]

/-- Graphs of the same shape get the same verdict. -/
theorem checkStructuredCfg : Cfg.checkStructuredCfg g = Cfg.checkStructuredCfg g' := by
  have hv : ∀ d, (Rules.verdicts g d).all (·.2) = (Rules.verdicts g' d).all (·.2) := by
    intro d
    rw [Bool.eq_iff_iff, Rules.all_iff, Rules.all_iff, Rules.All, Rules.All, h.mkCtx]
    exact ⟨h.allIn, h.symm.allIn⟩
  simp only [Cfg.checkStructuredCfg, checkWith, h.compute, h.certifiedFor, h.wellFormed?, hv,
    h.acyclicWith, h.fwdTable]

end Fn.SameShape

#leanspv_verify_axioms Fn.SameShape.checkStructuredCfg

end LeanSpv.Cfg
