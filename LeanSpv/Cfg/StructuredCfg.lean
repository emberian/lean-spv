import LeanSpv.Cfg.Dominance

/-!
# Structured control-flow validity (`LeanSpv.Cfg.StructuredCfg`)

A port of the `Valid` predicate of `vendor/imperial-popl23/StructuredDominanceCFG.als` (Klimis et
al., POPL 2023): construct definitions, exit rules, `OpSwitch` rules, and structural acyclicity,
plus the well-formedness that Alloy's signatures give for free and `OpPhi` predecessor completeness.

`StructurallyValid g` is stated over the path-defined relations of `Cfg.Dominance`. This file is the specification;
`checkStructuredCfgFast` (`Cfg.FastCfg`) decides it (`checkStructuredCfgFast_iff` in `Cfg.FastSound`).

Each rule keeps the name of its Alloy predicate. Two readings are made explicit:

* Alloy functions such as `loopConstruct[h.outerInnerLoop]` or `caseConstruct[sw.branchSet]` are
  applied there to *sets* of headers, although their parameters are written for a single header.
  Taken literally `caseConstruct[S]` is the set of blocks dominated by *every* member of `S`, hence
  empty for two or more targets. Here every construct belongs to one header and quantification over
  headers is explicit.
* `NobranchBetweenCaseConstructs` then has to say "branch from one case construct *to another*": the
  edge must leave the first construct and enter the second, so that entering an `OpSwitch` nested in
  a case construct is not a branch between case constructs.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core (Id)

variable {ι : Type}

/-! ## Well-formedness implicit in the Alloy signatures -/

/-- All predecessors of `b`, once per edge source. -/
def Fn.preds (g : Fn ι) (b : Id) : List Id := g.labels.filter fun a => (g.succs a).contains b

/-- Every `OpPhi` has exactly one incoming pair per predecessor block. -/
def phisComplete (g : Fn ι) : Prop :=
  ∀ b ∈ g.blocks, ∀ p ∈ b.phis,
    (p.incoming.map (·.2)).Nodup ∧
    (∀ a ∈ g.preds b.label, a ∈ p.incoming.map (·.2)) ∧
    (∀ a ∈ p.incoming.map (·.2), a ∈ g.preds b.label)

/-- Non-empty, uniquely labelled, no dangling edge, complete phis, a loop merge block that is neither
the continue target nor the header, and distinct conditional targets. -/
structure WellFormed (g : Fn ι) : Prop where
  nonempty   : g.blocks ≠ []
  nodup      : g.labels.Nodup
  targets    : ∀ a ∈ g.labels, ∀ b ∈ g.structSucc a, b ∈ g.labels
  phis       : phisComplete g
  loopMerge : ∀ b ∈ g.blocks, ∀ m c, b.merge = .loopMerge m c → m ≠ c ∧ m ≠ b.label
  /-- SPIR-V 1.6: "True Label and False Label must be different labels." -/
  condTargets : ∀ b ∈ g.blocks, ∀ x t f, b.term = .branchCond x t f → t ≠ f

namespace Rules

variable (g : Fn ι) (d : DomRel)

/-! ## Block classification -/

def isLoop (a : Id) : Bool := (g.contOf a).isSome
def isHeader (a : Id) : Bool := (g.mergeOf a).isSome
def isSel (a : Id) : Bool := isHeader g a && !isLoop g a
def isSwitch (a : Id) : Bool := match g.block? a with
  | some b => match b.term with
    | .switch .. => true
    | _ => false
  | none => false
/-- `branch` as Alloy sees it: the operand list of the terminator. -/
def isMergeOf (h m : Id) : Bool := g.mergeOf h == some m
def isContOf (h c : Id) : Bool := g.contOf h == some c

/-- Structurally reachable blocks. -/
def R : List Id := g.labels.filter d.reach
def loops : List Id := (R g d).filter (isLoop g)
def switches : List Id := (R g d).filter (isSwitch g)
def headers : List Id := (R g d).filter (isHeader g)
def conts : List Id := (loops g d).filterMap g.contOf
/-- Case targets: `OpSwitch` targets other than that switch's merge block. -/
def cases (sw : Id) : List Id := (g.succs sw).filter fun t => !isMergeOf g sw t
def caseTargets : List Id := (switches g d).flatMap (cases g)
def isEdge (a b : Id) : Bool := (g.succs a).contains b

/-- `B` dominated by the merge block of `h`. -/
def mergeDom (h b : Id) : Bool := match g.mergeOf h with
  | some m => d.sdom m b
  | none => false

/-- "A back edge is an edge `D → B` whose head `B` structurally dominates its tail `D`." -/
def backEdge (a b : Id) : Bool := isEdge g a b && d.sdom b a

/-- Structural edges other than back edges. -/
def fwdSucc (a : Id) : List Id := (g.structSucc a).filter fun b => !backEdge g d a b

/-! ## Constructs -/

def selectionConstruct (h b : Id) : Bool := isSel g h && d.sdom h b && !mergeDom g d h b

/-- Blocks dominated by the continue target `c` and post-dominated by the back-edge block. -/
def continueConstruct (c b : Id) : Bool :=
  d.sdom c b && (loops g d).any fun h => isContOf g h c &&
    (R g d).any fun e => backEdge g d e h && d.spdom e b

def loopConstruct (h b : Id) : Bool :=
  isLoop g h && d.sdom h b && !mergeDom g d h b &&
    !(match g.contOf h with | some c => continueConstruct g d c b | none => false)

def caseConstruct (t b : Id) : Bool :=
  d.sdom t b && (switches g d).any fun sw => (cases g sw).contains t && !mergeDom g d sw b

/-- The sets the rules quantify over, each construct tabulated as `(header, blocks)`. -/
structure Ctx where
  R : List Id
  loops : List Id
  switches : List Id
  headers : List Id
  conts : List Id
  caseTargets : List Id
  /-- `constructHeader = HeaderBlock + LoopHeader.continue + (SwitchBlock.branchSet - merge)`. -/
  constructHeaders : List Id
  loopT : List (Id × List Id)
  selT : List (Id × List Id)
  contT : List (Id × List Id)
  caseT : List (Id × List Id)

def mkCtx : Ctx :=
  let r := R g d
  let tab hs (k : Id → Id → Bool) := hs.map fun h => (h, r.filter (k h))
  let hs := headers g d
  let cs := (conts g d).eraseDups
  let ts := (caseTargets g d).eraseDups
  { R := r, loops := loops g d, switches := switches g d, headers := hs,
    conts := cs, caseTargets := ts,
    constructHeaders := r.filter fun a => hs.contains a || cs.contains a || ts.contains a,
    loopT := tab (loops g d) (loopConstruct g d),
    selT := tab (hs.filter (isSel g)) (selectionConstruct g d),
    contT := tab cs (continueConstruct g d),
    caseT := tab ts (caseConstruct g d) }

variable (c : Ctx)

def Ctx.loopC (h b : Id) : Bool := lookup c.loopT h b
def Ctx.selC (h b : Id) : Bool := lookup c.selT h b
def Ctx.contC (h b : Id) : Bool := lookup c.contT h b
def Ctx.caseC (h b : Id) : Bool := lookup c.caseT h b

/-- The constructs headed by `a`, each as its list of blocks (a block can head several). -/
def constructsAt (a : Id) : List (List Id) :=
  ((c.loopT ++ c.selT ++ c.contT ++ c.caseT).filter (·.1 == a)).map (·.2)

def contains (o i : Id) : Bool := (constructsAt c o).any fun co => !co.isEmpty &&
  if c.constructHeaders.contains i then
    (constructsAt c i).any fun ci => !ci.isEmpty && ci.all co.contains
  else co.contains i

/-- Headers of the innermost constructs containing `b`. -/
def innermostHeaders (b : Id) : List Id :=
  let hs := c.constructHeaders.filter fun h => contains c h b
  hs.filter fun h => hs.all fun h' => h' == h || !contains c h h'

/-- Every construct that is headed by an innermost header of `b` and contains `b` contains `x`. -/
def inInnermost (hs : List Id) (b x : Id) : Bool :=
  !hs.isEmpty && hs.all fun h => (constructsAt c h).all fun k => !k.contains b || k.contains x

/-- Innermost among the headers in `hs` for the construct family `k`. -/
def innermostOf (hs : List Id) (k : Id → Id → Bool) (b : Id) : List Id :=
  let cs := hs.filter fun h => k h b
  cs.filter fun h => cs.all fun h' => h' == h || !k h h'

def innermostLoop (b : Id) : List Id := innermostOf c.loops (c.loopC) b
def innermostContinue (b : Id) : List Id :=
  innermostOf c.conts (c.contC) b
def innermostSwitch (b : Id) : List Id :=
  innermostOf c.switches (c.selC) b

/-- `exitEdge`: a branch that leaves the innermost construct around its source. -/
def exitEdge (b x : Id) : Bool :=
  let hs := innermostHeaders c b
  isEdge g b x && !hs.isEmpty && !inInnermost c hs b x

/-- Edges from the blocks of `s` to the blocks of `t`, as pairs. -/
def edgesBetween (s t : Id → Bool) : List (Id × Id) :=
  (c.R.filter s).flatMap fun a => (((g.succs a).eraseDups).filter t).map fun b => (a, b)

/-! ## The validity rules (names as in `StructuredDominanceCFG.als`) -/

def UniqueMergeBlock : Prop :=
  ∀ a ∈ c.headers, ∀ b ∈ c.headers, a ≠ b → g.mergeOf a ≠ g.mergeOf b

def HeaderBlockStrictlyStructurallyDominatesItsMergeBlock : Prop :=
  ∀ a ∈ c.headers, ∀ m ∈ (g.mergeOf a).toList, a ≠ m ∧ d.sdom a m = true

def BackEdgesBranchToLoopHeader : Prop :=
  ∀ a ∈ c.R, ∀ b ∈ g.succs a, backEdge g d a b = true → isLoop g b = true

/-- Parallel edges count separately. -/
def OneBackEdgeBranchingToLoopHeader : Prop :=
  ∀ h ∈ c.loops, (c.R.flatMap fun a =>
    if backEdge g d a h then (g.succs a).filter (· == h) else []).length = 1

def LoopHeaderStructurallyDominatesContinueTarget : Prop :=
  ∀ h ∈ c.loops, ∀ ct ∈ (g.contOf h).toList, d.sdom h ct = true

def ContinueTargetStructurallyDominatesBackEdge : Prop :=
  ∀ h ∈ c.loops, ∀ ct ∈ (g.contOf h).toList, ∀ e ∈ c.R, backEdge g d e h = true →
    d.sdom ct e = true

def BackEdgeStructurallyPostDominatesContinueTarget : Prop :=
  ∀ h ∈ c.loops, ∀ ct ∈ (g.contOf h).toList, ∀ e ∈ c.R, backEdge g d e h = true →
    d.spdom e ct = true

/-- "If a construct contains another header block, it also contains that header's merge block."
*Another* means other than the loop, selection or switch header the construct belongs to; a continue
target or case target that is itself a header does count. -/
def ConstructContainsAnotherHeader : Prop :=
  (∀ p ∈ c.loopT ++ c.selT, ∀ i ∈ c.headers, i ≠ p.1 → i ∈ p.2 →
    ∀ m ∈ (g.mergeOf i).toList, m ∈ p.2) ∧
  (∀ p ∈ c.contT, ∀ i ∈ c.headers, isContOf g i p.1 = false → i ∈ p.2 →
    ∀ m ∈ (g.mergeOf i).toList, m ∈ p.2) ∧
  (∀ p ∈ c.caseT, ∀ i ∈ c.headers, i ∈ p.2 → ∀ m ∈ (g.mergeOf i).toList, m ∈ p.2)

def ValidBreakBlock : Prop :=
  ∀ b ∈ c.R, ∀ l ∈ innermostLoop c b, ∀ o ∈ c.loops, o ≠ l → c.loopC o l = true →
    ∀ m ∈ (g.mergeOf o).toList, isEdge g b m = false

def ValidContinueBlock : Prop :=
  ∀ b ∈ c.R, ∀ l ∈ innermostLoop c b, ∀ o ∈ c.loops, o ≠ l → c.loopC o l = true →
    ∀ ct ∈ (g.contOf o).toList, isEdge g b ct = false

def ValidBranchToOuterOpSwitchMerge : Prop :=
  ∀ b ∈ c.R, ∀ sw ∈ c.switches, c.selC sw b = true →
    (∃ i ∈ innermostSwitch c b, i ≠ sw) →
    ∀ x ∈ c.switches, x ≠ sw → c.selC x sw = true →
      ∀ m ∈ (g.mergeOf x).toList, isEdge g b m = false

def InvalidBranchToOuterOpSwitchMerge : Prop :=
  ∀ b ∈ c.R, ∀ h ∈ c.loops, c.loopC h b = true → ∀ sw ∈ c.switches,
    (∃ t ∈ cases g sw, ∀ x ∈ c.R, c.loopC h x = true → c.caseC t x = true) →
    ∀ x ∈ c.switches, x ≠ sw → c.selC x sw = true →
      ∀ m ∈ (g.mergeOf x).toList, isEdge g b m = false

def NobranchBetweenCaseConstructs : Prop :=
  ∀ s ∈ c.switches, ∀ s' ∈ c.switches, s ≠ s' → ∀ t ∈ cases g s, ∀ t' ∈ cases g s',
    ∀ e ∈ edgesBetween g c (fun a => c.caseC t a && !c.caseC t' a)
      (fun b => c.caseC t' b && !c.caseC t b), False

/-- "All branches into a construct from reachable blocks outside the construct must be to the
header block." -/
def BranchesBetweenConstructs : Prop :=
  ∀ h ∈ c.constructHeaders, ∀ k ∈ constructsAt c h, ∀ a ∈ c.R, a ∉ k → ∀ b ∈ g.succs a,
    b ∈ k → b = h

def OpSwitchBlockDominatesAllItsCases : Prop :=
  ∀ s ∈ c.switches, ∀ t ∈ cases g s, d.sdom s t = true

def AtMostOneBranchToAnotherCaseConstruct : Prop :=
  ∀ s ∈ c.switches, ∀ t ∈ cases g s, (edgesBetween g c (c.caseC t) fun b =>
    c.selC s b && b != s && !c.caseC t b).length ≤ 1

def CaseConstructBranchedToByAtMostOneOther : Prop :=
  ∀ s ∈ c.switches, ∀ t ∈ cases g s, (edgesBetween g c (fun a =>
    c.selC s a && a != s && !c.caseC t a) (c.caseC t)).length ≤ 1

/-- Index just past the last occurrence of `a`. -/
def afterLast (l : List Id) (a : Id) : Nat := l.length - l.reverse.idxOf a

def caseBranches (t u : Id) : Bool := c.R.any fun a => c.caseC t a && isEdge g a u

/-- Rules (a), (b), (c) on the order of `OpSwitch` target operands. -/
def OrderOfOpSwitchTargetOperands : Prop :=
  ∀ s ∈ c.switches, ∀ dflt ∈ ((g.succs s).head?).toList,
    (∀ t ∈ (g.succs s).tail, ∀ u ∈ (g.succs s).tail, t ≠ u →
      c.R.any (c.caseC t) = true → c.R.any (c.caseC u) = true →
      (caseBranches g c t u = true ∨ (caseBranches g c t dflt = true ∧ dflt ∉ (g.succs s).tail ∧
        caseBranches g c dflt u = true)) →
      (g.succs s).tail.idxOf u = afterLast (g.succs s).tail t) ∧
    (∀ t ∈ (g.succs s).tail, ∀ x ∈ ((g.succs s).tail.take (afterLast (g.succs s).tail t)).drop
      ((g.succs s).tail.idxOf t), x = t)

def EntryBlockIsNotTargeted : Prop := ∀ a ∈ g.labels, isEdge g a g.entry = false

/-- `OpLoopMerge` precedes `OpBranch` or `OpBranchConditional`. -/
def OpLoopMergeSecondToLast : Prop :=
  ∀ h ∈ c.loops, isSwitch g h = false ∧ ((g.succs h).length = 1 ∨ (g.succs h).length = 2)

/-- `OpSelectionMerge` precedes `OpBranchConditional` or `OpSwitch`. -/
def OpSelectionMergeSecondToLast : Prop :=
  ∀ h ∈ c.headers, isSel g h = true → isSwitch g h = false → (g.succs h).length = 2

/-- `SwitchBlock in SelectionHeader`. -/
def SwitchIsSelectionHeader : Prop := ∀ s ∈ c.switches, isSel g s = true

/-- A non-header block may have two successors only if one of the edges is an exit edge. -/
def MultipleOutEdges : Prop :=
  ∀ b ∈ c.R, isHeader g b = false → (g.succs b).eraseDups.length > 1 →
    ∃ x ∈ g.succs b, exitEdge g c b x = true

/-- The exits a branch `a → b` out of the innermost construct around `a` may take. -/
def allowedExit (a b : Id) : Bool :=
  let hs := innermostHeaders c a
  let ls := innermostLoop c a
  let ic := innermostContinue c a
  let is := innermostSwitch c a
  let isBack := c.loops.any (backEdge g d a)
  let allConts := hs.all c.conts.contains
  let loopInCont := ic.isEmpty || ls.any fun l => ic.any fun k => c.contC k l
  -- normal exit from a construct
  hs.any (isMergeOf g · b) ||
  -- the back-edge block leaves the continue construct for the loop's merge block
  (allConts && c.loops.any fun l => hs.any (isContOf g l) && backEdge g d a l && isMergeOf g l b) ||
  -- the back edge itself
  (allConts && c.loops.any fun l => ic.any (isContOf g l) && backEdge g d a l && l == b) ||
  -- break from, or continue, the innermost loop
  (!isBack && loopInCont && ls.any fun l => isMergeOf g l b || isContOf g l b) ||
  -- break from the innermost OpSwitch
  ((ic.isEmpty || is.any fun s => ic.any fun k => c.contC k s) &&
    (ls.isEmpty || is.any fun s => ls.any fun l => c.loopC l s) && is.any (isMergeOf g · b))

/-- Falling through from one case construct to another of the same `OpSwitch`. A block that heads
both a case construct and a nested construct may only fall through from outside the nested one. -/
def caseFallthrough (a b : Id) : Bool :=
  let ha := innermostHeaders c a
  let hb := innermostHeaders c b
  c.switches.any (fun s => ha.any (isEdge g s) && hb.any (isEdge g s)) &&
    !(ha.any fun h => (isHeader g h || c.conts.contains h) &&
      inInnermost c (innermostHeaders c h) h a)

def ExitingTheConstruct : Prop :=
  ∀ a ∈ c.R, ∀ b ∈ g.succs a, a ≠ b → exitEdge g c a b = true →
    caseFallthrough g c a b = true ∨ allowedExit g d c a b = true

def BranchToContinue : Prop :=
  ∀ l ∈ c.loops, ∀ ct ∈ (g.contOf l).toList, l ≠ ct → ∀ a ∈ c.R,
    c.loopC l a = false → isEdge g a ct = true → backEdge g d a ct = true

def AvoidConditionalBranchOnLoopHeader : Prop :=
  ∀ l ∈ c.loops, (g.succs l).length = 2 →
    ∃ b ∈ g.succs l, isMergeOf g l b = true ∨ isContOf g l b = true

/-- All rules but `StructurallyAcyclic`, which is about paths. -/
structure AllIn : Prop where
  uniqueMerge : UniqueMergeBlock g c
  headerDomMerge : HeaderBlockStrictlyStructurallyDominatesItsMergeBlock g d c
  backEdgesToLoop : BackEdgesBranchToLoopHeader g d c
  oneBackEdge : OneBackEdgeBranchingToLoopHeader g d c
  loopDomCont : LoopHeaderStructurallyDominatesContinueTarget g d c
  contDomBack : ContinueTargetStructurallyDominatesBackEdge g d c
  backPostDomCont : BackEdgeStructurallyPostDominatesContinueTarget g d c
  containsHeader : ConstructContainsAnotherHeader g c
  validBreak : ValidBreakBlock g c
  validContinue : ValidContinueBlock g c
  validOuterSwitch : ValidBranchToOuterOpSwitchMerge g c
  invalidOuterSwitch : InvalidBranchToOuterOpSwitchMerge g c
  noBranchBetweenCases : NobranchBetweenCaseConstructs g c
  branchesBetween : BranchesBetweenConstructs g c
  switchDomCases : OpSwitchBlockDominatesAllItsCases g d c
  caseOut : AtMostOneBranchToAnotherCaseConstruct g c
  caseIn : CaseConstructBranchedToByAtMostOneOther g c
  switchOrder : OrderOfOpSwitchTargetOperands g c
  entryNotTargeted : EntryBlockIsNotTargeted g
  loopMergeLast : OpLoopMergeSecondToLast g c
  selMergeLast : OpSelectionMergeSecondToLast g c
  switchIsSel : SwitchIsSelectionHeader g c
  multipleOut : MultipleOutEdges g c
  exiting : ExitingTheConstruct g d c
  branchToCont : BranchToContinue g d c
  avoidCondLoop : AvoidConditionalBranchOnLoopHeader g c

/-- The rules, with the constructs taken from `g` and its dominance relations. -/
def All : Prop := AllIn g d (mkCtx g d)

/-- Removing back edges leaves no structural cycle: no path from a successor of `a` back to `a`. -/
def StructurallyAcyclic : Prop :=
  ∀ a ∈ R g d, ∀ b ∈ fwdSucc g d a, ¬ PathIn (fwdSucc g d) anyNode b a

end Rules

/-! ## Validity -/

/-- A function body is structurally valid: well-formed, and for the (unique) structural reachability,
dominance and post-dominance relations every rule of the POPL 2023 model holds. -/
def StructurallyValid (g : Fn ι) : Prop :=
  WellFormed g ∧ ∃ d : DomRel, d.Correct g ∧ Rules.All g d ∧ Rules.StructurallyAcyclic g d

end LeanSpv.Cfg
