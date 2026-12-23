import LeanSpv.Core.AxiomGate

/-!
# Search trees for the enumerations of the grammar (`LeanSpv.Core.WordTree`)

A table from numbers to constructors that is one closed term. Looking up a number copies nothing in the kernel, unlike a
definition by nested `if`, and gives the constructor itself, so what the kernel computes from it is computed once.
-/

namespace LeanSpv.Core

inductive WordTree (α : Type) where
  | leaf (key : Nat) (value : α)
  /-- Keys below `key` are on the left. -/
  | node (key : Nat) (left right : WordTree α)

namespace WordTree

variable {α : Type}

def find? : WordTree α → Nat → Option α
  | leaf k a, n => bif Nat.beq n k then some a else none
  | node k l r, n => bif Nat.blt n k then l.find? n else r.find? n

def all (p : Nat → α → Bool) : WordTree α → Bool
  | leaf k a => p k a
  | node _ l r => l.all p && r.all p

theorem of_find? {p : Nat → α → Bool} {n : Nat} {a : α} : ∀ {t : WordTree α}, t.all p = true → t.find? n = some a → p n a = true
  | leaf k b, h, hf => by
    simp only [find?, cond_eq_ite, Nat.beq_eq] at hf
    split at hf
    · rename_i hn; cases hf; rw [hn]; exact h
    · cases hf
  | node k l r, h, hf => by
    simp only [all, Bool.and_eq_true] at h
    simp only [find?, cond_eq_ite] at hf
    split at hf
    · exact of_find? h.1 hf
    · exact of_find? h.2 hf

#leanspv_verify_axioms of_find?

end WordTree

end LeanSpv.Core
