import LeanSpv.Core.Types
import LeanSpv.Core.AxiomGate

/-!
# Maps keyed by ids (`LeanSpv.Core.IdMap`)

A binary trie over the bits of an id. `Std.HashMap` finds its buckets through `USize`, whose width is not
known to the kernel, so nothing computed with it can be evaluated in a proof. With these maps the decoder,
the validator, the checks and the lifter run in the kernel.
-/

namespace LeanSpv.Core

inductive Trie (α : Type) where
  | leaf
  | node (left : Trie α) (value : Option α) (right : Trie α)
  deriving Repr

namespace Trie

variable {α : Type}

/-! The kernel evaluates these two more than anything else, so they are written with the recursors: what the compiler of
recursive definitions makes of the readable form costs the kernel two to three times as much. The compiler of programs has no
use for recursors and gets the readable form, by a proved equation. -/

/-- The value at `k`. Node `0` is the root; the children of `k` are `2k + 1` and `2k + 2`. -/
noncomputable def get? (t : Trie α) : Nat → Option α :=
  Trie.rec (fun _ => none) (fun _ v _ left right k => Nat.rec v (fun j _ =>
    Bool.rec (right (Nat.div j 2)) (left (Nat.div j 2)) (Nat.beq (Nat.mod j 2) 0)) k) t

/-- Put `a` at `k`, which has to be below `2 ^ fuel - 1`. -/
noncomputable def insert (a : α) (fuel : Nat) : Trie α → Nat → Trie α :=
  Nat.rec (fun t _ => t) (fun _ ih t k => Trie.rec
    (Nat.rec (node leaf (some a) leaf) (fun j _ =>
      Bool.rec (node leaf none (ih leaf (Nat.div j 2))) (node (ih leaf (Nat.div j 2)) none leaf) (Nat.beq (Nat.mod j 2) 0)) k)
    (fun l v r _ _ => Nat.rec (node l (some a) r) (fun j _ =>
      Bool.rec (node l v (ih r (Nat.div j 2))) (node (ih l (Nat.div j 2)) v r) (Nat.beq (Nat.mod j 2) 0)) k) t) fuel

def getImpl : Trie α → Nat → Option α
  | leaf, _ => none
  | node l v r, k => match k with
    | 0 => v
    | j + 1 => bif Nat.beq (Nat.mod j 2) 0 then l.getImpl (Nat.div j 2) else r.getImpl (Nat.div j 2)

def insertImpl (a : α) : Nat → Trie α → Nat → Trie α
  | 0, t, _ => t
  | fuel + 1, leaf, k => match k with
    | 0 => node leaf (some a) leaf
    | j + 1 => bif Nat.beq (Nat.mod j 2) 0 then node (insertImpl a fuel leaf (Nat.div j 2)) none leaf
      else node leaf none (insertImpl a fuel leaf (Nat.div j 2))
  | fuel + 1, node l v r, k => match k with
    | 0 => node l (some a) r
    | j + 1 => bif Nat.beq (Nat.mod j 2) 0 then node (insertImpl a fuel l (Nat.div j 2)) v r
      else node l v (insertImpl a fuel r (Nat.div j 2))

@[csimp] theorem get?_eq_getImpl : @get? = @getImpl := by
  funext α t
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
    funext k
    cases k with
    | zero => rfl
    | succ j =>
      show (Bool.rec (r.get? (Nat.div j 2)) (l.get? (Nat.div j 2)) (Nat.beq (Nat.mod j 2) 0) : Option α) = _
      rw [hl, hr, getImpl]
      cases Nat.beq (Nat.mod j 2) 0 <;> rfl

@[csimp] theorem insert_eq_insertImpl : @insert = @insertImpl := by
  funext α a fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext t k
    cases t <;> cases k with
    | zero => rfl
    | succ j =>
      rw [insertImpl, ← ih]
      cases h : Nat.beq (Nat.mod j 2) 0 <;> simp only [insert, h, Bool.cond_true, Bool.cond_false]

@[simp] theorem get?_leaf (k : Nat) : (leaf : Trie α).get? k = none := rfl

theorem get?_node (l : Trie α) (v : Option α) (r : Trie α) (k : Nat) : (node l v r).get? k =
    if k = 0 then v else if k % 2 = 1 then l.get? (k / 2) else r.get? (k / 2 - 1) := by
  cases k with
  | zero => rfl
  | succ j =>
    show (Bool.rec (r.get? (j / 2)) (l.get? (j / 2)) (Nat.beq (j % 2) 0) : Option α) = _
    rw [ite_eq_right (by omega)]
    by_cases h : j % 2 = 0
    · rw [h, ite_eq_left (show (j + 1) % 2 = 1 by omega), show (j + 1) / 2 = j / 2 by omega]; rfl
    · rw [show j % 2 = 1 by omega, ite_eq_right (show ¬ (j + 1) % 2 = 1 by omega), show (j + 1) / 2 - 1 = j / 2 by omega]; rfl

theorem insert_node (a : α) (fuel : Nat) (l : Trie α) (v : Option α) (r : Trie α) (k : Nat) :
    (node l v r).insert a (fuel + 1) k = if k = 0 then node l (some a) r
      else if k % 2 = 1 then node (insert a fuel l (k / 2)) v r else node l v (insert a fuel r (k / 2 - 1)) := by
  cases k with
  | zero => rfl
  | succ j =>
    show (Bool.rec (node l v (insert a fuel r (j / 2))) (node (insert a fuel l (j / 2)) v r) (Nat.beq (j % 2) 0) : Trie α) = _
    rw [ite_eq_right (by omega)]
    by_cases h : j % 2 = 0
    · rw [h, ite_eq_left (show (j + 1) % 2 = 1 by omega), show (j + 1) / 2 = j / 2 by omega]; rfl
    · rw [show j % 2 = 1 by omega, ite_eq_right (show ¬ (j + 1) % 2 = 1 by omega), show (j + 1) / 2 - 1 = j / 2 by omega]; rfl

theorem insert_leaf (a : α) (fuel k : Nat) :
    (leaf : Trie α).insert a (fuel + 1) k = (node leaf none leaf).insert a (fuel + 1) k := by cases k <;> rfl

theorem get?_insert (a : α) : ∀ (fuel : Nat) (t : Trie α) (k j : Nat), k < 2 ^ fuel - 1 →
    (t.insert a fuel k).get? j = if j = k then some a else t.get? j
  | 0, _, k, _, h => by simp at h
  | fuel + 1, t, k, j, h => by
    have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    have key : ∀ (l : Trie α) (v : Option α) (r : Trie α),
        (if k = 0 then node l (some a) r
          else if k % 2 = 1 then node (insert a fuel l (k / 2)) v r
          else node l v (insert a fuel r (k / 2 - 1))).get? j =
        if j = k then some a else (node l v r).get? j := by
      intro l v r
      by_cases h0 : k = 0
      · by_cases hj : j = 0
        · simp [h0, hj, get?_node]
        · simp [h0, hj, get?_node]
      · by_cases h1 : k % 2 = 1
        · rw [ite_eq_right h0, ite_eq_left h1]
          simp only [get?_node]
          by_cases hj : j = 0
          · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega)]
          · by_cases hj1 : j % 2 = 1
            · simp only [hj, ite_false, hj1, ite_true, get?_insert a fuel l (k / 2) (j / 2) (by omega)]
              by_cases he : j = k
              · simp [he]
              · rw [ite_eq_right (show ¬ j / 2 = k / 2 by omega), ite_eq_right he]
            · simp only [hj, ite_false, hj1]
              rw [ite_eq_right (show ¬ j = k by omega)]
        · rw [ite_eq_right h0, ite_eq_right h1]
          simp only [get?_node]
          by_cases hj : j = 0
          · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega)]
          · by_cases hj1 : j % 2 = 1
            · simp only [hj, ite_false, hj1, ite_true]
              rw [ite_eq_right (show ¬ j = k by omega)]
            · simp only [hj, ite_false, hj1, get?_insert a fuel r (k / 2 - 1) (j / 2 - 1) (by omega)]
              by_cases he : j = k
              · simp [he]
              · rw [ite_eq_right (show ¬ j / 2 - 1 = k / 2 - 1 by omega), ite_eq_right he]
    cases t with
    | leaf =>
      have h' : (leaf : Trie α).get? j = (node leaf none leaf).get? j := by simp [get?_node]
      rw [h', insert_leaf, insert_node]; exact key leaf none leaf
    | node l v r => rw [insert_node]; exact key l v r

#leanspv_verify_axioms get?_eq_getImpl
#leanspv_verify_axioms insert_eq_insertImpl

end Trie

/-- A finite map from ids. -/
structure IdMap (α : Type) where
  trie : Trie α
  deriving Repr

namespace IdMap

variable {α : Type}

instance : EmptyCollection (IdMap α) := ⟨⟨.leaf⟩⟩
instance : Inhabited (IdMap α) := ⟨{}⟩

def get? (m : IdMap α) (k : Id) : Option α := m.trie.get? k.toNat

instance : GetElem? (IdMap α) Id α (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

def insert (m : IdMap α) (k : Id) (a : α) : IdMap α := ⟨m.trie.insert a 33 k.toNat⟩
def getD (m : IdMap α) (k : Id) (a : α) : α := (m.get? k).getD a
def contains (m : IdMap α) (k : Id) : Bool := (m.get? k).isSome

/-- Later entries win. -/
def insertMany (m : IdMap α) (l : List (Id × α)) : IdMap α := l.foldl (fun m p => m.insert p.1 p.2) m
def ofList (l : List (Id × α)) : IdMap α := insertMany {} l

@[simp] theorem getElem?_eq (m : IdMap α) (k : Id) : m[k]? = m.get? k := rfl
@[simp] theorem get?_empty (k : Id) : ({} : IdMap α).get? k = none := rfl

theorem get?_insert (m : IdMap α) (k j : Id) (a : α) :
    (m.insert k a).get? j = if j = k then some a else m.get? j := by
  unfold get? insert
  rw [Trie.get?_insert a 33 _ _ _ (by have := k.toNat_lt; omega)]
  simp only [UInt32.toNat_inj]

end IdMap

/-- A finite set of ids. -/
abbrev IdSet := IdMap Unit

namespace IdSet

def add (s : IdSet) (k : Id) : IdSet := s.insert k ()
def ofList (l : List Id) : IdSet := l.foldl add {}

theorem contains_add (s : IdSet) (k j : Id) : (add s k).contains j = (j == k || s.contains j) := by
  unfold add IdMap.contains
  rw [IdMap.get?_insert]
  by_cases h : j = k <;> simp [h]

theorem contains_ofList (l : List Id) (j : Id) : (ofList l).contains j = l.contains j := by
  have : ∀ (l : List Id) (s : IdSet), (l.foldl add s).contains j = (s.contains j || l.contains j) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons k l ih =>
      intro s
      rw [List.foldl_cons, ih, contains_add]
      simp only [List.contains_cons]
      cases j == k <;> cases s.contains j <;> simp
  rw [ofList, this]
  simp [IdMap.contains]

@[simp] theorem mem_add (s : IdSet) (k j : Id) : (add s k).contains j = true ↔ j = k ∨ s.contains j = true := by
  rw [contains_add, Bool.or_eq_true, beq_iff_eq]

@[simp] theorem not_mem_empty (j : Id) : ({} : IdSet).contains j = false := rfl

end IdSet

#leanspv_verify_axioms IdMap.get?_insert
#leanspv_verify_axioms IdSet.contains_ofList

end LeanSpv.Core
