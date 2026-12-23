import LeanSpv.Core.Types
import LeanSpv.Core.AxiomGate

/-!
# SPIR-V control-flow graphs and structural dominance (`LeanSpv.Cfg.Dominance`)

The CFG of a SPIR-V function together with the *structural* dominance relations of Klimis, Clark,
Baker, Neto, Wickerson & Donaldson ("Taking Back Control in an Intermediate Representation for GPU
Computing", POPL 2023; `vendor/imperial-popl23/StructuredDominanceCFG.als`), which the Khronos Group
adopted in SPIR-V 1.6 revision 2.

*Structural* means that paths follow `branch`, `merge` **and** `continue` edges
(`stucturalBranch = branchSet + merge + continue` in the Alloy model).

The relations are defined by paths (`Reach`, `SDom`, `SPDom`). `Cfg.FastCfg` computes them with set equations. For
other graphs there is a worklist closure (`closure`), which only ever returns nodes that a path reaches; a set that is
also closed under successors (`closedFrom`) contains every node a path reaches.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core (Id)

/-- The merge annotation of a block: `OpSelectionMerge`, `OpLoopMerge`, or none. -/
inductive MergeAnn where
  | none
  | selectionMerge (mergeBlock : Id)
  | loopMerge (mergeBlock continueTarget : Id)
  deriving DecidableEq, Repr, Inhabited

/-- `OpPhi`: `incoming` lists `(variable, parent block)` pairs. -/
structure Phi where
  result   : Id
  incoming : List (Id × Id)
  deriving DecidableEq, Repr, Inhabited

/-- Block termination instructions. -/
inductive Term where
  | branch (target : Id)
  | branchCond (cond ifTrue ifFalse : Id)
  /-- `OpSwitch`; selectors of up to 64 bits. -/
  | switch (selector default : Id) (cases : List (UInt64 × Id))
  | return_
  /-- `OpReturnValue`. -/
  | returnVal (value : Id)
  | unreachable
  deriving DecidableEq, Repr, Inhabited

/-- Successors in operand order. For `OpSwitch` the default target comes first, matching the Alloy
convention that `branch[0]` is the default block. -/
def Term.succs : Term → List Id
  | .branch t         => [t]
  | .branchCond _ t f => [t, f]
  | .switch _ d cs    => d :: cs.map (·.2)
  | .return_          => []
  | .returnVal _      => []
  | .unreachable      => []

/-- A basic block over an arbitrary body-instruction type `ι`. -/
structure Block (ι : Type) where
  label : Id
  merge : MergeAnn := .none
  phis  : List Phi := []
  body  : List ι := []
  term  : Term
  deriving DecidableEq, Repr, Inhabited

/-- A function body. The first block is the entry block. -/
structure Fn (ι : Type) where
  blocks : List (Block ι)
  deriving DecidableEq, Repr, Inhabited

namespace Fn

variable {ι : Type}

def labels (g : Fn ι) : List Id := g.blocks.map (·.label)

def entry (g : Fn ι) : Id := match g.blocks with
  | [] => 0
  | b :: _ => b.label

def block? (g : Fn ι) (l : Id) : Option (Block ι) := g.blocks.find? (·.label == l)

/-- Branch successors (`branch` / `branchSet`). -/
def succs (g : Fn ι) (l : Id) : List Id := match g.block? l with
  | some b => b.term.succs
  | none => []

/-- The `merge` edge. -/
def mergeOf (g : Fn ι) (l : Id) : Option Id := match g.block? l with
  | some b => match b.merge with
    | .selectionMerge m => some m
    | .loopMerge m _ => some m
    | .none => none
  | none => none

/-- The `continue` edge. -/
def contOf (g : Fn ι) (l : Id) : Option Id := match g.block? l with
  | some b => match b.merge with
    | .loopMerge _ c => some c
    | _ => none
  | none => none

/-- `stucturalBranch = branchSet + merge + continue`. -/
def structSucc (g : Fn ι) (l : Id) : List Id :=
  g.succs l ++ (g.mergeOf l).toList ++ (g.contOf l).toList

/-- `exitBlocks`: blocks without a branch successor. -/
def isExit (g : Fn ι) (l : Id) : Bool := g.labels.contains l && (g.succs l).isEmpty

end Fn

/-! ## Paths and their closure

Stated for any node type: `LeanSpv.Simt.Explore` uses them on machine states. -/

section
variable {α : Type}

/-- A path from `a` to `b` along `next`, every node of which satisfies `ok`. -/
inductive PathIn (next : α → List α) (ok : α → Bool) (a : α) : α → Prop where
  | refl : ok a = true → PathIn next ok a a
  | tail {b c : α} : PathIn next ok a b → c ∈ next b → ok c = true → PathIn next ok a c

variable [BEq α] [LawfulBEq α]

/-- Worklist closure: `frontier` is still to be expanded, `seen` is everything found so far. -/
def closure (next : α → List α) (ok : α → Bool) : Nat → List α → List α → List α
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, a :: fr, seen =>
    let new := ((next a).filter fun c => ok c && !seen.contains c).eraseDups
    closure next ok n (new ++ fr) (new ++ seen)

/-- Nodes reachable from `a` inside `ok`. -/
def reachList (next : α → List α) (ok : α → Bool) (fuel : Nat) (a : α) : List α :=
  if ok a then closure next ok fuel [a] [a] else []

/-- `s` contains `a` (when `a` is allowed) and is closed under allowed successors. -/
def closedFrom (next : α → List α) (ok : α → Bool) (a : α) (s : List α) : Bool :=
  (!ok a || s.contains a) && s.all fun b => (next b).all fun c => !ok c || s.contains c

theorem closure_sound {next : α → List α} {ok : α → Bool} {a : α} :
    ∀ (n : Nat) (fr seen : List α),
      (∀ b ∈ fr, PathIn next ok a b) → (∀ b ∈ seen, PathIn next ok a b) →
      ∀ b ∈ closure next ok n fr seen, PathIn next ok a b
  | 0, _, _, _, hs => hs
  | _ + 1, [], _, _, hs => hs
  | n + 1, x :: fr, seen, hf, hs => by
    have hnew : ∀ b ∈ ((next x).filter fun c => ok c && !seen.contains c).eraseDups,
        PathIn next ok a b := by
      intro b hb
      have hb := List.mem_eraseDups.mp hb
      simp only [List.mem_filter, Bool.and_eq_true] at hb
      exact .tail (hf x (by simp)) hb.1 hb.2.1
    apply closure_sound n
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hnew b h
      · exact hf b (by simp [h])
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hnew b h
      · exact hs b h

theorem mem_reachList_iff {next : α → List α} {ok : α → Bool} {fuel : Nat} {a b : α}
    (hc : closedFrom next ok a (reachList next ok fuel a) = true) :
    b ∈ reachList next ok fuel a ↔ PathIn next ok a b := by
  constructor
  · intro h
    unfold reachList at h
    split at h
    · rename_i hok
      exact closure_sound fuel [a] [a] (by simp; exact .refl hok) (by simp; exact .refl hok) b h
    · simp at h
  · intro h
    simp only [closedFrom, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.contains_iff_mem] at hc
    induction h with
    | refl ha => simpa [ha] using hc.1
    | tail _ hn hok ih => simpa [hok] using hc.2 _ ih _ hn

omit [BEq α] [LawfulBEq α] in
theorem PathIn.head {next : α → List α} {ok : α → Bool} {a b c : α} (ha : ok a = true)
    (hb : b ∈ next a) (p : PathIn next ok b c) : PathIn next ok a c := by
  induction p with
  | refl h => exact .tail (.refl ha) hb h
  | tail _ hn hok ih => exact .tail ih hn hok

end

/-! ## Structural reachability, dominance, post-dominance -/

variable {ι : Type}

/-- Every node allowed. -/
def anyNode : Id → Bool := fun _ => true

/-- Every node except `x` allowed (`StructurallyReachableBlock - through`). -/
def except (x : Id) : Id → Bool := fun b => b != x

/-- `b` is structurally reachable from the entry block. -/
def Reach (g : Fn ι) (b : Id) : Prop := PathIn g.structSucc anyNode g.entry b

/-- `a` structurally dominates `b`: `b` is structurally reachable and every structural path from the
entry block to `b` includes `a`. -/
def SDom (g : Fn ι) (a b : Id) : Prop :=
  a ∈ g.labels ∧ Reach g b ∧ ¬ PathIn g.structSucc (except a) g.entry b

/-- `b` structurally post-dominates `a`: `b` is structurally reachable from `a` and every structural
path from `a` to an exit block includes `b`. -/
def SPDom (g : Fn ι) (b a : Id) : Prop :=
  a ∈ g.labels ∧ b ∈ g.labels ∧ PathIn g.structSucc anyNode a b ∧
    ∀ e, g.isExit e = true → ¬ PathIn g.structSucc (except b) a e

/-- The three structural relations as Boolean functions; the validity rules read nothing else. -/
structure DomRel where
  reach : Id → Bool
  sdom  : Id → Id → Bool
  /-- `spdom b a`: `b` post-dominates `a`. -/
  spdom : Id → Id → Bool

/-- The relations agree with the path definitions. -/
structure DomRel.Correct (g : Fn ι) (d : DomRel) : Prop where
  reach : ∀ b, d.reach b = true ↔ Reach g b
  sdom  : ∀ a b, d.sdom a b = true ↔ SDom g a b
  spdom : ∀ b a, d.spdom b a = true ↔ SPDom g b a

/-- The path definitions determine the relations. -/
theorem DomRel.Correct.unique {g : Fn ι} {d e : DomRel} (hd : d.Correct g) (he : e.Correct g) :
    d = e := by
  have h1 : d.reach = e.reach := funext fun b =>
    Bool.eq_iff_iff.mpr ((hd.reach b).trans (he.reach b).symm)
  have h2 : d.sdom = e.sdom := funext fun a => funext fun b =>
    Bool.eq_iff_iff.mpr ((hd.sdom a b).trans (he.sdom a b).symm)
  have h3 : d.spdom = e.spdom := funext fun a => funext fun b =>
    Bool.eq_iff_iff.mpr ((hd.spdom a b).trans (he.spdom a b).symm)
  cases d; cases e; simp_all

/-- Is `b` in the row of `a`? -/
def lookup (t : List (Id × List Id)) (a b : Id) : Bool := match t.find? (·.1 == a) with
  | some r => r.2.contains b
  | none => false

theorem lookup_map {ls : List Id} {f : Id → List Id} {a b : Id} :
    lookup (ls.map fun x => (x, f x)) a b = true ↔ a ∈ ls ∧ b ∈ f a := by
  unfold lookup
  induction ls with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst h; simp
    · have h' : a ≠ x := fun e => h e.symm
      simp only [List.map_cons, List.find?_cons, List.mem_cons, h', false_or]
      simpa [beq_eq_false_iff_ne.mpr h] using ih

#leanspv_verify_axioms DomRel.Correct.unique
#leanspv_verify_axioms mem_reachList_iff

end LeanSpv.Cfg
