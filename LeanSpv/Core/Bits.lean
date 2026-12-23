import LeanSpv.Core.IdMap

/-!
# Sets of numbers as bits of a number (`LeanSpv.Core.Bits`)

The kernel evaluates `&&&`, `|||`, `^^^`, shifts, `log2` and comparison of numerals with a bignum library, so a set of
small numbers held in one `Nat` costs one step per operation, whatever its size. `Rep` relates such a number to a
predicate on things that have positions.
-/

namespace LeanSpv.Core.Bits

/-- `k r`, with `r` evaluated first. The kernel is lazy: without this an accumulator becomes a deep term. -/
def force {α : Type} (r : Nat) (k : Nat → α) : α := match r with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp] theorem force_eq {α : Type} (r : Nat) (k : Nat → α) : force r k = k r := by cases r <;> rfl

/-- `1 <<< i`. -/
def bit (i : Nat) : Nat := 1 <<< i

@[simp] theorem testBit_bit (i j : Nat) : (bit i).testBit j = decide (i = j) := by
  rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- The elements of `s` that `t` lacks. -/
def diff (s t : Nat) : Nat := s ^^^ (s &&& t)

@[simp] theorem testBit_diff (s t i : Nat) : (diff s t).testBit i = (s.testBit i && !t.testBit i) := by
  simp only [diff, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> rfl

/-- The numbers below `n`. -/
def below (n : Nat) : Nat := 2 ^ n - 1

@[simp] theorem testBit_below (n i : Nat) : (below n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i

theorem eq_zero_iff {s : Nat} : s = 0 ↔ ∀ i, s.testBit i = false :=
  ⟨fun h i => by simp [h], fun h => Nat.eq_of_testBit_eq fun i => by simp [h i]⟩

theorem ne_zero_iff {s : Nat} : s ≠ 0 ↔ ∃ i, s.testBit i = true := by
  rw [Ne, eq_zero_iff, Classical.not_forall]; simp

/-- The union of `f x` for `x` in a list, and `acc`. -/
def orAll {α : Type} (f : α → Nat) : List α → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => force (acc ||| f x) (orAll f xs)

@[simp] theorem testBit_orAll {α : Type} (f : α → Nat) (i : Nat) : ∀ (l : List α) (acc : Nat),
    (orAll f l acc).testBit i = (acc.testBit i || l.any fun x => (f x).testBit i)
  | [], acc => by simp [orAll]
  | x :: xs, acc => by simp [orAll, testBit_orAll f i xs, Bool.or_assoc]

/-- The intersection of `f x` for `x` in a list, and `acc`. -/
def andAll {α : Type} (f : α → Nat) : List α → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => force (acc &&& f x) (andAll f xs)

@[simp] theorem testBit_andAll {α : Type} (f : α → Nat) (i : Nat) : ∀ (l : List α) (acc : Nat),
    (andAll f l acc).testBit i = (acc.testBit i && l.all fun x => (f x).testBit i)
  | [], acc => by simp [andAll]
  | x :: xs, acc => by simp [andAll, testBit_andAll f i xs, Bool.and_assoc]

/-- The elements of a set, largest first. -/
def elemsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, s => bif Nat.beq s 0 then [] else force s.log2 fun k => k :: force (s ^^^ bit k) (elemsAux fuel)

def elems (s : Nat) : List Nat := elemsAux s s

theorem mem_elemsAux (i : Nat) : ∀ (fuel s : Nat), s ≤ fuel → (i ∈ elemsAux fuel s ↔ s.testBit i = true)
  | 0, s, h => by simp [elemsAux, Nat.le_zero.mp h]
  | fuel + 1, s, h => by
    unfold elemsAux
    by_cases h0 : s = 0
    · simp [h0]
    · have h1 : s.testBit s.log2 = true := Nat.testBit_log2 h0
      have h2 : s ^^^ bit s.log2 < 2 ^ s.log2 := by
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [Nat.testBit_xor, testBit_bit]
        by_cases he : s.log2 = j
        · subst he; simp [h1]
        · have : s < 2 ^ j := (Nat.log2_lt h0).mp (by omega)
          simp [he, Nat.testBit_lt_two_pow this]
      have h3 : 2 ^ s.log2 ≤ s := Nat.log2_self_le h0
      have hb : Nat.beq s 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
      rw [hb, Bool.cond_false]
      simp only [force_eq, List.mem_cons]
      rw [mem_elemsAux i fuel _ (by omega), Nat.testBit_xor, testBit_bit]
      by_cases he : s.log2 = i
      · subst he; simp [h1]
      · have he' : i ≠ s.log2 := fun h => he h.symm
        simp [he, he']

@[simp] theorem mem_elems {i s : Nat} : i ∈ elems s ↔ s.testBit i = true := mem_elemsAux i s s (Nat.le_refl s)

theorem nodup_elemsAux : ∀ (fuel s : Nat), s ≤ fuel → (elemsAux fuel s).Nodup
  | 0, s, h => by simp [elemsAux]
  | fuel + 1, s, h => by
    unfold elemsAux
    by_cases hb : Nat.beq s 0 = true
    · rw [hb, Bool.cond_true]; exact List.nodup_nil
    · rw [Bool.not_eq_true] at hb
      have hs : s ≠ 0 := by
        intro h; rw [h] at hb; cases hb
      rw [hb, Bool.cond_false]
      simp only [force_eq, List.nodup_cons]
      have h1 : s.testBit s.log2 = true := Nat.testBit_log2 hs
      have h2 : s ^^^ bit s.log2 < 2 ^ s.log2 := by
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [Nat.testBit_xor, testBit_bit]
        by_cases he : s.log2 = j
        · subst he; simp [h1]
        · have : s < 2 ^ j := (Nat.log2_lt hs).mp (by omega)
          simp [he, Nat.testBit_lt_two_pow this]
      have h3 : 2 ^ s.log2 ≤ s := Nat.log2_self_le hs
      refine ⟨fun hm => ?_, nodup_elemsAux fuel _ (by omega)⟩
      rw [mem_elemsAux _ fuel _ (by omega), Nat.testBit_lt_two_pow h2] at hm
      cases hm

theorem nodup_elems (s : Nat) : (elems s).Nodup := nodup_elemsAux s s (Nat.le_refl s)

/-! ## Tables by position -/

/-- Insert at `k`; the fuel suffices for every `k`. -/
def set {α : Type} (t : Trie α) (k : Nat) (a : α) : Trie α := t.insert a (k + 1) k

@[simp] theorem get?_set {α : Type} (t : Trie α) (k j : Nat) (a : α) :
    (set t k a).get? j = if j = k then some a else t.get? j := by
  refine Trie.get?_insert a (k + 1) t k j ?_
  have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  omega

/-- The number at `k`, or `0`. -/
def at0 (t : Trie Nat) (k : Nat) : Nat := match t.get? k with
  | some r => r
  | none => 0

/-- Tabulate `f` by the positions `p`. -/
def table {α β : Type} (p : α → Nat) (f : α → β) (l : List α) : Trie β := l.foldl (fun t x => set t (p x) (f x)) .leaf

theorem get?_table {α β : Type} {p : α → Nat} {f : α → β} {l : List α} (hp : ∀ x ∈ l, ∀ y ∈ l, p x = p y → f x = f y)
    {x : α} (hx : x ∈ l) : (table p f l).get? (p x) = some (f x) := by
  suffices ∀ (l' : List α) (t : Trie β), (∀ y ∈ l', y ∈ l) → (x ∈ l' ∨ t.get? (p x) = some (f x)) →
      (l'.foldl (fun t x => set t (p x) (f x)) t).get? (p x) = some (f x) from this l _ (fun _ h => h) (.inl hx)
  intro l'
  induction l' with
  | nil => intro t _ h; simpa using h
  | cons y l' ih =>
    intro t hl h
    refine ih _ (fun z hz => hl z (by simp [hz])) ?_
    by_cases he : p x = p y
    · right; rw [get?_set, ite_eq_left he, hp x hx y (hl y (by simp)) he]
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl he
        · exact .inl h
      · right; rw [get?_set, ite_eq_right he]; exact h

/-- Unite `v` with what the table has at `k`. -/
def add (t : Trie Nat) (k v : Nat) : Trie Nat := force (at0 t k ||| v) (set t k)

@[simp] theorem at0_leaf (k : Nat) : at0 .leaf k = 0 := rfl

theorem at0_set (t : Trie Nat) (k j v : Nat) : at0 (set t k v) j = if j = k then v else at0 t j := by
  simp only [at0, get?_set]
  by_cases h : j = k <;> simp [h]

theorem testBit_add (t : Trie Nat) (k v j i : Nat) :
    (at0 (add t k v) j).testBit i = ((at0 t j).testBit i || (decide (j = k) && v.testBit i)) := by
  simp only [add, force_eq, at0_set]
  by_cases h : j = k <;> simp [h]

/-- For each pair `(k, v)`, `v` is united with the entry at `k`. -/
def gather (l : List (Nat × Nat)) (t : Trie Nat := .leaf) : Trie Nat := l.foldl (fun t p => add t p.1 p.2) t

theorem testBit_gather (l : List (Nat × Nat)) (t : Trie Nat) (j i : Nat) :
    (at0 (gather l t) j).testBit i = true ↔ (at0 t j).testBit i = true ∨ ∃ p ∈ l, p.1 = j ∧ p.2.testBit i = true := by
  unfold gather
  induction l generalizing t with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih, testBit_add]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp, or_assoc]
    constructor <;> rintro (h | ⟨h1, h2⟩ | h) <;> simp_all

/-! ## Sets of things that have positions -/

/-- The elements of `s` are the positions of the things of `dom` that satisfy `P`. -/
def Rep {α : Type} (dom : α → Prop) (p : α → Nat) (s : Nat) (P : α → Prop) : Prop :=
  ∀ i, s.testBit i = true ↔ ∃ a, dom a ∧ p a = i ∧ P a

namespace Rep

variable {α : Type} {dom : α → Prop} {p : α → Nat} {s t : Nat} {P Q : α → Prop}

/-- Different things have different positions. -/
abbrev Inj (dom : α → Prop) (p : α → Nat) : Prop := ∀ a b, dom a → dom b → p a = p b → a = b

theorem at_ (h : Rep dom p s P) (hp : Inj dom p) {a : α} (ha : dom a) : s.testBit (p a) = true ↔ P a := by
  rw [h]
  exact ⟨fun ⟨b, hb, he, hP⟩ => hp b a hb ha he ▸ hP, fun h => ⟨a, ha, rfl, h⟩⟩

theorem congr (h : Rep dom p s P) (hPQ : ∀ a, dom a → (P a ↔ Q a)) : Rep dom p s Q := fun i => by
  rw [h i]
  exact ⟨fun ⟨a, h1, h2, h3⟩ => ⟨a, h1, h2, (hPQ a h1).mp h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨a, h1, h2, (hPQ a h1).mpr h3⟩⟩

theorem and (h : Rep dom p s P) (h' : Rep dom p t Q) (hp : Inj dom p) : Rep dom p (s &&& t) fun a => P a ∧ Q a := fun i => by
  rw [Nat.testBit_and, Bool.and_eq_true, h i]
  constructor
  · rintro ⟨⟨a, ha, rfl, h1⟩, h2⟩; exact ⟨a, ha, rfl, h1, (h'.at_ hp ha).mp h2⟩
  · rintro ⟨a, ha, rfl, h1, h2⟩; exact ⟨⟨a, ha, rfl, h1⟩, (h'.at_ hp ha).mpr h2⟩

theorem or (h : Rep dom p s P) (h' : Rep dom p t Q) : Rep dom p (s ||| t) fun a => P a ∨ Q a := fun i => by
  rw [Nat.testBit_or, Bool.or_eq_true, h i, h' i]
  constructor
  · rintro (⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩)
    · exact ⟨a, h1, h2, .inl h3⟩
    · exact ⟨a, h1, h2, .inr h3⟩
  · rintro ⟨a, h1, h2, h3 | h3⟩
    · exact .inl ⟨a, h1, h2, h3⟩
    · exact .inr ⟨a, h1, h2, h3⟩

theorem diff (h : Rep dom p s P) (h' : Rep dom p t Q) (hp : Inj dom p) : Rep dom p (diff s t) fun a => P a ∧ ¬ Q a := fun i => by
  rw [testBit_diff, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h i]
  constructor
  · rintro ⟨⟨a, ha, rfl, h1⟩, h2⟩; exact ⟨a, ha, rfl, h1, fun hq => h2 ((h'.at_ hp ha).mpr hq)⟩
  · rintro ⟨a, ha, rfl, h1, h2⟩; exact ⟨⟨a, ha, rfl, h1⟩, fun hq => h2 ((h'.at_ hp ha).mp hq)⟩

theorem zero : Rep dom p 0 fun _ => False := fun i => by simp

theorem bit {a : α} (ha : dom a) : Rep dom p (bit (p a)) fun b => b = a := fun i => by
  rw [testBit_bit, decide_eq_true_eq]
  exact ⟨fun h => ⟨a, ha, h, rfl⟩, fun ⟨b, _, h, e⟩ => e ▸ h⟩

theorem eq_zero (h : Rep dom p s P) : s = 0 ↔ ∀ a, dom a → ¬ P a := by
  rw [eq_zero_iff]
  constructor
  · intro h0 a ha hP
    have := (h (p a)).mpr ⟨a, ha, rfl, hP⟩
    rw [h0] at this; cases this
  · intro h0 i
    rw [← Bool.not_eq_true, h i]
    rintro ⟨a, ha, _, hP⟩; exact h0 a ha hP

theorem ne_zero (h : Rep dom p s P) : s ≠ 0 ↔ ∃ a, dom a ∧ P a := by
  rw [Ne, h.eq_zero]; simp

/-- Quantification over the elements. -/
theorem any (h : Rep dom p s P) {f : Nat → Bool} : (elems s).any f = true ↔ ∃ a, dom a ∧ P a ∧ f (p a) = true := by
  simp only [List.any_eq_true, mem_elems, h _]
  constructor
  · rintro ⟨_, ⟨a, h1, rfl, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨_, ⟨a, h1, rfl, h2⟩, h3⟩

theorem all (h : Rep dom p s P) {f : Nat → Bool} : (elems s).all f = true ↔ ∀ a, dom a → P a → f (p a) = true := by
  simp only [List.all_eq_true, mem_elems, h _]
  constructor
  · intro h' a h1 h2; exact h' _ ⟨a, h1, rfl, h2⟩
  · rintro h' _ ⟨a, h1, rfl, h2⟩; exact h' a h1 h2

/-- The union of sets that are given for the elements of a set. -/
theorem bind {β : Type} {dom' : β → Prop} {p' : β → Nat} {f : Nat → Nat} {R : α → β → Prop} (h : Rep dom p s P)
    (hf : ∀ a, dom a → P a → Rep dom' p' (f (p a)) (R a)) : Rep dom' p' (orAll f (elems s) 0) fun b => ∃ a, dom a ∧ P a ∧ R a b := fun i => by
  rw [testBit_orAll, Nat.zero_testBit, Bool.false_or, h.any]
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    obtain ⟨b, h4, h5, h6⟩ := (hf a h1 h2 i).mp h3
    exact ⟨b, h4, h5, a, h1, h2, h6⟩
  · rintro ⟨b, h4, h5, a, h1, h2, h6⟩
    exact ⟨a, h1, h2, (hf a h1 h2 i).mpr ⟨b, h4, h5, h6⟩⟩

/-- The positions of a list. -/
theorem ofList {l : List α} (hl : ∀ a ∈ l, dom a) : Rep dom p (orAll (fun a => Bits.bit (p a)) l 0) (· ∈ l) := fun i => by
  simp only [testBit_orAll, Nat.zero_testBit, Bool.false_or, List.any_eq_true, testBit_bit, decide_eq_true_eq]
  exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, hl a h1, h2, h1⟩, fun ⟨a, _, h2, h1⟩ => ⟨a, h1, h2⟩⟩

end Rep

#leanspv_verify_axioms mem_elems
#leanspv_verify_axioms Rep.bind

end LeanSpv.Core.Bits
