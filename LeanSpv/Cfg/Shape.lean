import LeanSpv.Cfg.FastSound

/-!
# Structured control flow depends on the shape of the graph only (`LeanSpv.Cfg.Shape`)

`checkStructuredCfgFast` reads labels, merge annotations, phis and branch targets. A translation that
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

theorem all {f : Block ι → Bool} {f' : Block κ → Bool} (hf : ∀ b b', b.SameShape b' → f b = f' b') : g.blocks.all f = g'.blocks.all f' := by
  unfold Fn.SameShape at h
  generalize g.blocks = bs at h
  generalize g'.blocks = bs' at h
  induction h with
  | nil => rfl
  | cons hb _ ih => simp only [List.all_cons, ih, hf _ _ hb]

theorem nodes (p : Id → Nat) : g.blocks.map (mkNode p) = g'.blocks.map (mkNode p) := by
  unfold Fn.SameShape at h
  generalize g.blocks = bs at h
  generalize g'.blocks = bs' at h
  induction h with
  | nil => rfl
  | @cons b b' _ _ hb _ ih =>
    have hs : b.term.isSwitch = b'.term.isSwitch := by
      have := hb.term
      revert this
      cases b.term <;> cases b'.term <;> simp [Term.SameShape, Term.isSwitch]
    simp only [List.map_cons, ih, mkNode, hb.label, hb.merge, hb.term.succs, hs]

/-- Graphs of the same shape get the same verdict. -/
theorem checkStructuredCfgFast : Cfg.checkStructuredCfgFast g = Cfg.checkStructuredCfgFast g' := by
  have hp : posOf g (positions g) = posOf g' (positions g') := by
    funext a; simp only [posOf, positions, h.labels, h.length]
  have hc : ∀ p, closed g p = closed g' p := by
    intro p
    have hempty : g.blocks.isEmpty = g'.blocks.isEmpty := by
      have := h.length
      cases h1 : g.blocks <;> cases h2 : g'.blocks <;> simp_all
    unfold closed
    rw [hempty, h.labels]
    congr 1
    exact h.all fun b b' hb => by rw [hb.term.succs, hb.merge, h.length]
  have hw : ∀ p F, wellFormed g p F = wellFormed g' p F := by
    intro p F
    unfold wellFormed
    dsimp only
    rw [h.length]
    congr 1
    · congr 1
      · exact h.all fun b b' hb => by rw [hb.phis, hb.label]
      · exact h.all fun b b' hb => by rw [hb.merge, hb.label]
    · refine h.all fun b b' hb => ?_
      have := hb.term
      revert this
      cases b.term <;> cases b'.term <;> simp +contextual [Term.SameShape]
  simp only [Cfg.checkStructuredCfgFast, Facts.make, hp, hc, hw, h.nodes, h.entry, h.length]

end Fn.SameShape

#leanspv_verify_axioms Fn.SameShape.checkStructuredCfgFast

end LeanSpv.Cfg
