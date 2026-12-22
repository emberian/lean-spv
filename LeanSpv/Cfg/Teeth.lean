import LeanSpv.Cfg.StructuredCfg

/-!
# Accepted and rejected control-flow graphs (`LeanSpv.Cfg.Teeth`)

Named examples from Klimis et al. (POPL 2023) and `StructuredDominanceCFG.als`, decided in the
kernel. `rejected_not_valid` turns each rejection into a refutation of `StructurallyValid`, and the
`violations` equations pin *which* rule fires, so a rule that stopped working would break a proof
here rather than silently accept.
-/

namespace LeanSpv.Cfg.Teeth

open LeanSpv.Core (Id)

/-- A block without instructions. -/
def blk (label : Id) (merge : MergeAnn) (term : Term) : Block Unit := { label, merge, term }

def cond (t f : Id) : Term := .branchCond 100 t f

/-- Decide a rejection and turn it into `¬ StructurallyValid`. -/
theorem rejected_not_valid {ι : Type} {g : Fn ι}
    (h : (certified g && !checkStructuredCfg g) = true) : ¬ StructurallyValid g := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact not_valid_of_rejected h.1 h.2

/-! ## Accepted -/

/-- `for (..) { for (..) { if (a) break; if (b) continue; body } if (c) continue; if (d) break; }`:
nested loops, each with an early `break` and an early `continue`. -/
def nestedLoop : Fn Unit := ⟨[
  blk 1 .none (.branch 2),
  blk 2 (.loopMerge 20 19) (.branch 3),                 -- outer header
  blk 3 (.loopMerge 12 11) (.branch 4),                 -- inner header
  blk 4 (.selectionMerge 6) (cond 5 6),
  blk 5 .none (.branch 12),                             -- break (inner)
  blk 6 (.selectionMerge 8) (cond 7 8),
  blk 7 .none (.branch 11),                             -- continue (inner)
  blk 8 .none (.branch 11),
  blk 11 .none (.branch 3),                             -- inner back edge
  blk 12 (.selectionMerge 14) (cond 13 14),
  blk 13 .none (.branch 19),                            -- continue (outer)
  blk 14 (.selectionMerge 16) (cond 15 16),
  blk 15 .none (.branch 20),                            -- break (outer)
  blk 16 .none (.branch 19),
  blk 19 .none (.branch 2),                             -- outer back edge
  blk 20 .none .return_]⟩

theorem nestedLoop_valid : StructurallyValid nestedLoop :=
  checkStructuredCfg_sound _ (by decide +kernel)

/-- POPL 2023 Fig. 3: a `do … while` loop whose `if` breaks early. Under ordinary dominance the loop's
merge block `7` would fall into the selection construct headed by `3`. -/
def earlyBreak : Fn Unit := ⟨[
  blk 1 .none (.branch 2),
  blk 2 (.loopMerge 7 6) (.branch 3),
  blk 3 (.selectionMerge 5) (cond 4 7),
  blk 4 .none (.branch 5),
  blk 5 .none (.branch 6),
  blk 6 .none (cond 2 7),
  blk 7 .none .return_]⟩

theorem earlyBreak_valid : StructurallyValid earlyBreak :=
  checkStructuredCfg_sound _ (by decide +kernel)

/-- `loop_example` of the Alloy model: the continue target is unreachable along branches but
structurally reachable, so its edge is a back edge and the loop is valid. -/
def loopExample : Fn Unit := ⟨[
  blk 1 .none (.branch 2),
  blk 2 (.loopMerge 3 4) (.branch 3),
  blk 3 .none .return_,
  blk 4 .none (.branch 2)]⟩

theorem loopExample_valid : StructurallyValid loopExample :=
  checkStructuredCfg_sound _ (by decide +kernel)

/-- An `OpSwitch` whose first case falls through to the second. -/
def switchFallthrough : Fn Unit := ⟨[
  blk 1 (.selectionMerge 5) (.switch 100 4 [(0, 2), (1, 3)]),
  blk 2 .none (.branch 3),
  blk 3 .none (.branch 5),
  blk 4 .none (.branch 5),
  blk 5 .none .return_]⟩

theorem switchFallthrough_valid : StructurallyValid switchFallthrough :=
  checkStructuredCfg_sound _ (by decide +kernel)

/-! ## Rejected -/

/-- A cycle `2 ⇄ 3` entered at both `2` and `3`. Neither block dominates the other, so there is no back
edge and no possible loop header. -/
def irreducible : Fn Unit := ⟨[
  blk 1 (.selectionMerge 4) (cond 2 3),
  blk 2 .none (.branch 3),
  blk 3 .none (cond 2 4),
  blk 4 .none .return_]⟩

theorem irreducible_rejected : ¬ StructurallyValid irreducible :=
  rejected_not_valid (by decide +kernel)

theorem irreducible_violations : violations irreducible = ["StructurallyAcyclic"] := by
  decide +kernel

/-- Block `2` leaves the selection headed by `1` for `5`, past the merge block `4`. Since `4` no
longer dominates `5`, block `5` counts as part of the selection and `4 → 5` branches back into it. -/
def bypassMerge : Fn Unit := ⟨[
  blk 1 (.selectionMerge 4) (cond 2 3),
  blk 2 .none (.branch 5),
  blk 3 .none (.branch 4),
  blk 4 .none (.branch 5),
  blk 5 .none .return_]⟩

theorem bypassMerge_rejected : ¬ StructurallyValid bypassMerge :=
  rejected_not_valid (by decide +kernel)

theorem bypassMerge_violations : violations bypassMerge = ["BranchesBetweenConstructs"] := by
  decide +kernel

/-- `invalid_example` of the Alloy model: header `3` lies in the continue construct of loop `2`, its
merge block `4` does not. -/
def invalidExample : Fn Unit := ⟨[
  blk 1 .none (.branch 2),
  blk 2 (.loopMerge 5 3) (.branch 3),
  blk 3 (.selectionMerge 4) (cond 2 5),
  blk 4 .none (.branch 5),
  blk 5 .none .return_]⟩

theorem invalidExample_rejected : ¬ StructurallyValid invalidExample :=
  rejected_not_valid (by decide +kernel)

theorem invalidExample_containsHeader :
    "ConstructContainsAnotherHeader" ∈ violations invalidExample := by decide +kernel

/-- POPL 2023 Fig. 9 (left): a loop header that is its own continue target although the back edge
comes from another block, as older `spirv-opt` inlining produced. -/
def selfContinue : Fn Unit := ⟨[
  blk 1 .none (.branch 2),
  blk 2 (.loopMerge 4 2) (.branch 3),
  blk 3 .none (cond 2 4),
  blk 4 .none .return_]⟩

theorem selfContinue_rejected : ¬ StructurallyValid selfContinue :=
  rejected_not_valid (by decide +kernel)

theorem selfContinue_postDom :
    "BackEdgeStructurallyPostDominatesContinueTarget" ∈ violations selfContinue := by decide +kernel

/-- Block `2` branches into the interior of the selection construct headed by `4`. -/
def intoInterior : Fn Unit := ⟨[
  blk 1 (.selectionMerge 8) (cond 2 4),
  blk 2 .none (.branch 5),
  blk 4 (.selectionMerge 7) (cond 5 6),
  blk 5 .none (.branch 7),
  blk 6 .none (.branch 7),
  blk 7 .none (.branch 8),
  blk 8 .none .return_]⟩

theorem intoInterior_rejected : ¬ StructurallyValid intoInterior :=
  rejected_not_valid (by decide +kernel)

/-- The merge block's `OpPhi` lists one of its two predecessors. -/
def phiMissing : Fn Unit := ⟨[
  blk 1 (.selectionMerge 4) (cond 2 3),
  blk 2 .none (.branch 4),
  blk 3 .none (.branch 4),
  { label := 4, phis := [⟨50, [(100, 2)]⟩], term := .return_ }]⟩

theorem phiMissing_rejected : ¬ StructurallyValid phiMissing :=
  rejected_not_valid (by decide +kernel)

theorem phiMissing_violations : violations phiMissing = ["WellFormed"] := by decide +kernel

#leanspv_verify_axioms nestedLoop_valid
#leanspv_verify_axioms earlyBreak_valid
#leanspv_verify_axioms loopExample_valid
#leanspv_verify_axioms switchFallthrough_valid
#leanspv_verify_axioms irreducible_rejected
#leanspv_verify_axioms irreducible_violations
#leanspv_verify_axioms bypassMerge_rejected
#leanspv_verify_axioms bypassMerge_violations
#leanspv_verify_axioms invalidExample_rejected
#leanspv_verify_axioms invalidExample_containsHeader
#leanspv_verify_axioms selfContinue_rejected
#leanspv_verify_axioms selfContinue_postDom
#leanspv_verify_axioms intoInterior_rejected
#leanspv_verify_axioms phiMissing_rejected
#leanspv_verify_axioms phiMissing_violations

end LeanSpv.Cfg.Teeth
