import LeanSpv.Memory.VulkanModel

/-!
# Verified bit-matrix relations (`LeanSpv.Memory.BitRel`)

A relation on `n` events is represented by one natural number holding its `n × n` bit matrix.
`RelImpl n r` is a bit matrix together with the proof that it represents `r`, and there is one instance
per operator of the relational algebra. Everything reduces in the kernel: matrices are `Nat` literals
and all loops are structural.
-/

namespace LeanSpv.Memory

open LeanSpv.Core

/-! ## Bit operations -/

/-- Bit `i` of `m`, through operations the kernel evaluates on literals. -/
def tb (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem tb_eq (m i : Nat) : tb m i = m.testBit i := by
  have h : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) % 2 := Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff, tb, h, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

/-- The union of the `f a` with `a < k` and `p a`. -/
def orSel : Nat → (Nat → Bool) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | k + 1, p, f => cond (p k) (Nat.lor (orSel k p f) (f k)) (orSel k p f)

theorem testBit_orSel (k : Nat) (p : Nat → Bool) (f : Nat → Nat) (j : Nat) :
    (orSel k p f).testBit j = true ↔ ∃ a, a < k ∧ p a = true ∧ (f a).testBit j = true := by
  induction k with
  | zero => simp [orSel]
  | succ k ih =>
    have key : (orSel (k + 1) p f).testBit j = true ↔
        (orSel k p f).testBit j = true ∨ (p k = true ∧ (f k).testBit j = true) := by
      rw [orSel]
      cases hp : p k with
      | false => simp
      | true =>
        have : Nat.lor (orSel k p f) (f k) = orSel k p f ||| f k := rfl
        rw [Bool.cond_true, this]; simp
    rw [key, ih]
    constructor
    · rintro (⟨a, h1, h2, h3⟩ | ⟨h2, h3⟩)
      · exact ⟨a, by omega, h2, h3⟩
      · exact ⟨k, by omega, h2, h3⟩
    · rintro ⟨a, h1, h2, h3⟩
      by_cases hak : a = k
      · subst hak; exact .inr ⟨h2, h3⟩
      · exact .inl ⟨a, by omega, h2, h3⟩

/-- The set `{i < n | p i}`. -/
def bits (n : Nat) (p : Nat → Bool) : Nat := orSel n p fun i => Nat.shiftLeft 1 i

theorem testBit_bits (n : Nat) (p : Nat → Bool) (i : Nat) :
    (bits n p).testBit i = true ↔ i < n ∧ p i = true := by
  have h1 : ∀ a, (Nat.shiftLeft 1 a).testBit i = decide (a = i) := by
    intro a
    have : Nat.shiftLeft 1 a = 2 ^ a := by
      have := Nat.shiftLeft_eq 1 a; simpa using this
    rw [this, Nat.testBit_two_pow]
  rw [bits, testBit_orSel]
  constructor
  · rintro ⟨a, h, hp, ha⟩
    rw [h1] at ha; have := of_decide_eq_true ha; subst this; exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨i, h, hp, by rw [h1]; simp⟩

/-- The matrix whose row `i < n` is `f i`. -/
def rows (n : Nat) (f : Nat → Nat) : Nat :=
  orSel n (fun _ => true) fun i => Nat.shiftLeft (Nat.mod (f i) (Nat.pow 2 n)) (Nat.mul i n)

/-- Entry `(i, j)`. -/
def ent (n m i j : Nat) : Bool := tb m (Nat.add (Nat.mul i n) j)

/-- Row `i`, with the higher rows above it. -/
def row (n m i : Nat) : Nat := Nat.shiftRight m (Nat.mul i n)

theorem ent_eq (n m i j : Nat) : ent n m i j = m.testBit (i * n + j) := tb_eq _ _

theorem testBit_row (n m i j : Nat) : (row n m i).testBit j = ent n m i j := by
  rw [ent_eq]; exact Nat.testBit_shiftRight ..

theorem ent_rows {n : Nat} (f : Nat → Nat) {i j : Nat} (hi : i < n) (hj : j < n) :
    ent n (rows n f) i j = (f i).testBit j := by
  have hrow : ∀ a, (Nat.shiftLeft (Nat.mod (f a) (Nat.pow 2 n)) (Nat.mul a n)).testBit (i * n + j)
      = (decide (a * n ≤ i * n + j) && (decide (i * n + j - a * n < n)
        && (f a).testBit (i * n + j - a * n))) := by
    intro a
    have : Nat.shiftLeft (Nat.mod (f a) (Nat.pow 2 n)) (Nat.mul a n) = (f a % 2 ^ n) <<< (a * n) := rfl
    rw [this, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  rw [Bool.eq_iff_iff, ent_eq, rows, testBit_orSel]
  constructor
  · rintro ⟨a, ha, -, h⟩
    rw [hrow] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hai : a = i := by
      rcases Nat.lt_trichotomy a i with hlt | heq | hgt
      · have : (a + 1) * n ≤ i * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at this; omega
      · exact heq
      · have : (i + 1) * n ≤ a * n := Nat.mul_le_mul_right n hgt
        rw [Nat.succ_mul] at this; omega
    subst hai
    have : a * n + j - a * n = j := by omega
    rw [this] at h; exact h.2.2
  · intro h
    refine ⟨i, hi, rfl, ?_⟩
    rw [hrow]
    have : i * n + j - i * n = j := by omega
    simp [this, hj, h]

/-! Matrix operators. They take evaluated matrices, so that no operand is computed twice. -/

def mstor (n a : Nat) : Nat := rows n fun i => cond (tb a i) (Nat.shiftLeft 1 i) 0
def mcross (n a b : Nat) : Nat := rows n fun i => cond (tb a i) b 0
def minv (n a : Nat) : Nat := rows n fun i => bits n fun j => ent n a j i
def mcomp (n a b : Nat) : Nat := rows n fun i => orSel n (ent n a i) (row n b)
/-- One round of Warshall's algorithm: paths may now also pass through `k`. -/
def mstep (n m k : Nat) : Nat := rows n fun i =>
  cond (ent n m i k) (Nat.lor (row n m i) (row n m k)) (row n m i)

/-! ## Representations of sets and relations -/

/-- `m` represents the set `s` of events below `n`. -/
class SetImpl (n : Nat) (s : ESet) where
  m : Nat
  get : ∀ i, i < n → (tb m i = true ↔ s i)
  bdd : ∀ i, s i → i < n

/-- `m` represents the relation `r` on events below `n`. `closed` lets composition range over `k < n`
while allowing the unrestricted identity. -/
class RelImpl (n : Nat) (r : Rel) where
  m : Nat
  get : ∀ i j, i < n → j < n → (ent n m i j = true ↔ r i j)
  closed : ∀ i j, r i j → (i < n ↔ j < n)

/-- All pairs of `r` are below `n`. -/
class Rel.Bdd (n : Nat) (r : Rel) : Prop where
  bdd : ∀ i j, r i j → i < n ∧ j < n

section Instances

variable {n : Nat}

@[noinline] instance {ex : Exec} {p : Nat → Bool} : SetImpl ex.size (ex.isel p) where
  m := bits ex.size p
  get i hi := by rw [tb_eq, testBit_bits]; rfl
  bdd i h := h.1

@[noinline] instance {s t : ESet} [a : SetImpl n s] [b : SetImpl n t] : SetImpl n (s ∪ t) where
  m := Nat.lor a.m b.m
  get i hi := by
    rw [tb_eq, show Nat.lor a.m b.m = a.m ||| b.m from rfl, Nat.testBit_or, Bool.or_eq_true, ← tb_eq,
      ← tb_eq, a.get i hi, b.get i hi]; rfl
  bdd i h := h.elim (a.bdd i) (b.bdd i)

@[noinline] instance {s t : ESet} [a : SetImpl n s] [b : SetImpl n t] : SetImpl n (s ∩ t) where
  m := Nat.land a.m b.m
  get i hi := by
    rw [tb_eq, show Nat.land a.m b.m = a.m &&& b.m from rfl, Nat.testBit_and, Bool.and_eq_true,
      ← tb_eq, ← tb_eq, a.get i hi, b.get i hi]; rfl
  bdd i h := a.bdd i h.1

theorem testBit_diff (a b i : Nat) :
    (Nat.xor a (Nat.land a b)).testBit i = true ↔ a.testBit i = true ∧ ¬ b.testBit i = true := by
  rw [show Nat.xor a (Nat.land a b) = a ^^^ (a &&& b) from rfl, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> simp

@[noinline] instance {s t : ESet} [a : SetImpl n s] [b : SetImpl n t] : SetImpl n (s \ t) where
  m := Nat.xor a.m (Nat.land a.m b.m)
  get i hi := by
    rw [tb_eq, testBit_diff, ← tb_eq, ← tb_eq, a.get i hi, b.get i hi]; rfl
  bdd i h := a.bdd i h.1

@[noinline] instance {ex : Exec} {p : Nat → Nat → Bool} : RelImpl ex.size (ex.prel p) where
  m := rows ex.size fun i => bits ex.size (p i)
  get i j hi hj := by
    rw [ent_rows _ hi hj, testBit_bits]
    exact ⟨fun h => ⟨hi, hj, h.2⟩, fun h => ⟨hj, h.2.2⟩⟩
  closed i j h := ⟨fun _ => h.2.1, fun _ => h.1⟩

@[noinline] instance {r s : Rel} [a : RelImpl n r] [b : RelImpl n s] : RelImpl n (r ∪ s) where
  m := Nat.lor a.m b.m
  get i j hi hj := by
    rw [ent_eq, show Nat.lor a.m b.m = a.m ||| b.m from rfl, Nat.testBit_or, Bool.or_eq_true, ← ent_eq,
      ← ent_eq, a.get i j hi hj, b.get i j hi hj]; rfl
  closed i j h := h.elim (a.closed i j) (b.closed i j)

@[noinline] instance {r s : Rel} [a : RelImpl n r] [b : RelImpl n s] : RelImpl n (r ∩ s) where
  m := Nat.land a.m b.m
  get i j hi hj := by
    rw [ent_eq, show Nat.land a.m b.m = a.m &&& b.m from rfl, Nat.testBit_and, Bool.and_eq_true,
      ← ent_eq, ← ent_eq, a.get i j hi hj, b.get i j hi hj]; rfl
  closed i j h := a.closed i j h.1

@[noinline] instance {r s : Rel} [a : RelImpl n r] [b : RelImpl n s] : RelImpl n (r \ s) where
  m := Nat.xor a.m (Nat.land a.m b.m)
  get i j hi hj := by
    rw [ent_eq, testBit_diff, ← ent_eq, ← ent_eq, a.get i j hi hj, b.get i j hi hj]; rfl
  closed i j h := a.closed i j h.1

@[noinline] instance : RelImpl n Rel.id where
  m := rows n fun i => Nat.shiftLeft 1 i
  get i j hi hj := by
    have : Nat.shiftLeft 1 i = 2 ^ i := by have := Nat.shiftLeft_eq 1 i; simpa using this
    rw [ent_rows _ hi hj, this, Nat.testBit_two_pow]; simp
  closed i j h := by rw [show i = j from h]

@[noinline] instance {s : ESet} [a : SetImpl n s] : RelImpl n ⟦s⟧ where
  m := mstor n a.m
  get i j hi hj := by
    unfold mstor
    have : Nat.shiftLeft 1 i = 2 ^ i := by have := Nat.shiftLeft_eq 1 i; simpa using this
    rw [ent_rows _ hi hj, this, Rel.stor_apply, ← a.get i hi]
    cases tb a.m i <;> simp [Nat.testBit_two_pow]
  closed i j h := by rw [h.1]

@[noinline] instance {s t : ESet} [a : SetImpl n s] [b : SetImpl n t] : RelImpl n (s ×ˢ t) where
  m := mcross n a.m b.m
  get i j hi hj := by
    unfold mcross
    rw [ent_rows _ hi hj, Rel.cross_apply, ← a.get i hi, ← b.get j hj, tb_eq b.m]
    cases tb a.m i <;> simp
  closed i j h := ⟨fun _ => b.bdd j h.2, fun _ => a.bdd i h.1⟩

@[noinline] instance {r : Rel} [a : RelImpl n r] : RelImpl n (r ⁻¹ʳ) where
  m := minv n a.m
  get i j hi hj := by
    unfold minv
    rw [ent_rows _ hi hj, testBit_bits, a.get j i hj hi]; exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  closed i j h := (a.closed j i h).symm

@[noinline] instance {r s : Rel} [a : RelImpl n r] [b : RelImpl n s] : RelImpl n (r ⨾ s) where
  m := mcomp n a.m b.m
  get i j hi hj := by
    unfold mcomp
    rw [ent_rows _ hi hj, testBit_orSel]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      rw [testBit_row, b.get k j hk hj] at h2
      exact ⟨k, (a.get i k hi hk).1 h1, h2⟩
    · rintro ⟨k, h1, h2⟩
      have hk := (a.closed i k h1).1 hi
      exact ⟨k, hk, (a.get i k hi hk).2 h1, by rw [testBit_row, b.get k j hk hj]; exact h2⟩
  closed i j := fun ⟨k, h1, h2⟩ => (a.closed i k h1).trans (b.closed k j h2)

/-! ### Transitive closure (Warshall) -/

/-- Paths of `r` whose intermediate vertices are below `k`. -/
inductive Via (r : Rel) (k : Nat) : Nat → Nat → Prop
  | single {i j : Nat} : r i j → Via r k i j
  | tail {i m j : Nat} : Via r k i m → m < k → r m j → Via r k i j

theorem Via.trans {r : Rel} {k i m j : Nat} (h1 : Via r k i m) (hm : m < k) (h2 : Via r k m j) :
    Via r k i j := by
  induction h2 with
  | single h => exact .tail h1 hm h
  | tail _ hm' h ih => exact .tail ih hm' h

theorem Via.mono {r : Rel} {k k' i j : Nat} (hk : k ≤ k') (h : Via r k i j) : Via r k' i j := by
  induction h with
  | single h => exact .single h
  | tail _ hm h ih => exact .tail ih (by omega) h

theorem Via.succ_iff {r : Rel} {k i j : Nat} :
    Via r (k + 1) i j ↔ Via r k i j ∨ (Via r k i k ∧ Via r k k j) := by
  constructor
  · intro h
    induction h with
    | single h => exact .inl (.single h)
    | @tail m j _ hm h ih =>
      by_cases hmk : m = k
      · subst hmk
        exact .inr ⟨ih.elim (fun h => h) (fun h => h.1), .single h⟩
      · have hm' : m < k := by omega
        rcases ih with ih | ⟨ih1, ih2⟩
        · exact .inl (.tail ih hm' h)
        · exact .inr ⟨ih1, .tail ih2 hm' h⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact h.mono (by omega)
    · exact (h1.mono (by omega)).trans (by omega) (h2.mono (by omega))

/-- Warshall's algorithm on rows. -/
def tc (n m : Nat) : Nat → Nat
  | 0 => m
  | k + 1 => mstep n (tc n m k) k

theorem ent_tc {r : Rel} (a : RelImpl n r) (k : Nat) (hk : k ≤ n) {i j : Nat} (hi : i < n)
    (hj : j < n) : ent n (tc n a.m k) i j = true ↔ Via r k i j := by
  induction k generalizing i j with
  | zero =>
    rw [tc, a.get i j hi hj]
    constructor
    · exact .single
    · intro h; cases h with
      | single h => exact h
      | tail _ h _ => omega
  | succ k ih =>
    have hkn : k < n := by omega
    rw [tc, mstep, ent_rows _ hi hj, Via.succ_iff, ← ih (by omega) hi hj, ← ih (by omega) hi hkn,
      ← ih (by omega) hkn hj]
    cases h : ent n (tc n a.m k) i k with
    | false => simp [testBit_row]
    | true =>
      simp only [Bool.cond_true, true_and]
      rw [show ∀ x y, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true,
        testBit_row, testBit_row]

theorem plus_closed {r : Rel} (a : RelImpl n r) {i j : Nat} (h : (r ⁺ʳ) i j) : i < n ↔ j < n := by
  induction h with
  | single h => exact a.closed _ _ h
  | tail _ h ih => exact ih.trans (a.closed _ _ h)

@[noinline] instance {r : Rel} [a : RelImpl n r] : RelImpl n (r ⁺ʳ) where
  m := tc n a.m n
  get i j hi hj := by
    rw [ent_tc a n (Nat.le_refl n) hi hj]
    constructor
    · intro h; induction h with
      | single h => exact .single h
      | @tail m j _ hm h ih => exact .tail (ih hm) h
    · intro h; induction h with
      | single h => exact .single h
      | @tail m j h1 h ih => 
        have hm : m < n := (plus_closed a h1).1 hi
        exact .tail (ih hm) hm h
  closed i j h := plus_closed a h

@[noinline] instance {r : Rel} [RelImpl n r] : RelImpl n (Rel.rc r) := by delta Rel.rc; infer_instance
@[noinline] instance {r : Rel} [RelImpl n r] : RelImpl n (Rel.rai r) := by delta Rel.rai; infer_instance
@[noinline] instance {r : Rel} [RelImpl n r] : RelImpl n (Rel.twoplus r) := by delta Rel.twoplus; infer_instance
@[noinline] instance {r : Rel} [RelImpl n r] : RelImpl n (Rel.imm r) := by delta Rel.imm; infer_instance
@[noinline] instance {r : Rel} [RelImpl n r] : RelImpl n (Rel.star r) := by delta Rel.star; infer_instance

@[noinline] instance {ex : Exec} {r : Rel} [a : RelImpl n r] : RelImpl n (ex.chained r) where
  m := cond ex.chains a.m (RelImpl.m n (r ∩ Rel.id))
  get i j hi hj := by
    unfold Exec.chained
    cases ex.chains with
    | true => exact a.get i j hi hj
    | false => exact RelImpl.get (r := r ∩ Rel.id) i j hi hj
  closed i j h := by
    unfold Exec.chained at h
    split at h
    · exact a.closed i j h
    · exact a.closed i j h.1

/-- Union of a finite family. -/
def orList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => Nat.lor (f x) (orList f xs)

@[instance_reducible] def RelImpl.ofFamily {α : Type} (l : List α) (r : α → Rel) (a : ∀ x, RelImpl n (r x)) :
    RelImpl n (fun i j => ∃ x, x ∈ l ∧ r x i j) where
  m := orList (fun x => (a x).m) l
  get i j hi hj := by
    induction l with
    | nil => simp [orList, ent_eq]
    | cons x xs ih =>
      rw [orList, ent_eq, show ∀ x y, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or,
        Bool.or_eq_true, ← ent_eq, ← ent_eq, ih, (a x).get i j hi hj]
      simp
  closed i j := fun ⟨x, _, h⟩ => (a x).closed i j h

@[instance_reducible] def RelImpl.congr {r s : Rel} (a : RelImpl n r) (h : ∀ i j, r i j ↔ s i j) : RelImpl n s where
  m := a.m
  get i j hi hj := (a.get i j hi hj).trans (h i j)
  closed i j hs := a.closed i j ((h i j).2 hs)

/-! ### Boundedness -/

instance {ex : Exec} {p : Nat → Nat → Bool} : Rel.Bdd ex.size (ex.prel p) := ⟨fun _ _ h => ⟨h.1, h.2.1⟩⟩
instance {r s : Rel} [a : Rel.Bdd n r] [b : Rel.Bdd n s] : Rel.Bdd n (r ∪ s) :=
  ⟨fun i j h => h.elim (a.bdd i j) (b.bdd i j)⟩
instance {r s : Rel} [a : Rel.Bdd n r] : Rel.Bdd n (r ∩ s) := ⟨fun i j h => a.bdd i j h.1⟩
instance {r s : Rel} [a : Rel.Bdd n r] : Rel.Bdd n (r \ s) := ⟨fun i j h => a.bdd i j h.1⟩
instance {r s : Rel} [a : Rel.Bdd n r] [b : Rel.Bdd n s] : Rel.Bdd n (r ⨾ s) :=
  ⟨fun i j ⟨k, h1, h2⟩ => ⟨(a.bdd i k h1).1, (b.bdd k j h2).2⟩⟩
instance {r : Rel} [a : Rel.Bdd n r] : Rel.Bdd n (r ⁻¹ʳ) := ⟨fun i j h => (a.bdd j i h).symm⟩
instance {s : ESet} [a : SetImpl n s] : Rel.Bdd n ⟦s⟧ :=
  ⟨fun i j h => ⟨a.bdd i h.2, h.1 ▸ a.bdd i h.2⟩⟩
instance {s t : ESet} [a : SetImpl n s] [b : SetImpl n t] : Rel.Bdd n (s ×ˢ t) :=
  ⟨fun i j h => ⟨a.bdd i h.1, b.bdd j h.2⟩⟩
instance {r : Rel} [a : Rel.Bdd n r] : Rel.Bdd n (r ⁺ʳ) :=
  ⟨fun i j h => by
    induction h with
    | single h => exact a.bdd _ _ h
    | tail _ h ih => exact ⟨ih.1, (a.bdd _ _ h).2⟩⟩
instance {ex : Exec} : Rel.Bdd ex.size ex.asmo := by delta Exec.asmo; infer_instance
instance {ex : Exec} : Rel.Bdd ex.size ex.locord := by delta Exec.locord; infer_instance
instance {ex : Exec} : Rel.Bdd ex.size ex.dr := by delta Exec.dr; infer_instance
instance {ex : Exec} {r : Rel} {c : Cell} [Rel.Bdd ex.size r] : Rel.Bdd ex.size (ex.at_ r c) := by
  delta Exec.at_; infer_instance
instance {ex : Exec} {c : Cell} : Rel.Bdd ex.size (ex.frAt c) := by delta Exec.frAt; infer_instance

/-! ### Listing the pairs of a relation -/

/-- The entries of the matrix, each once. -/
def pairs (n m : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => ((List.range n).filter (ent n m i)).map (Prod.mk i)

theorem mem_pairs {r : Rel} (a : RelImpl n r) (hl : ∀ i j, r i j → i < n) {i j : Nat} :
    (i, j) ∈ pairs n a.m ↔ r i j := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hi, _, ⟨hj, h⟩, rfl, rfl⟩; exact (a.get _ _ hi hj).1 h
  · intro h
    have hi := hl i j h
    have hj := (a.closed i j h).1 hi
    exact ⟨i, hi, j, ⟨hj, (a.get i j hi hj).2 h⟩, rfl, rfl⟩

theorem pairs_nodup (n m : Nat) : (pairs n m).Nodup := by
  rw [pairs, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact (List.nodup_range.sublist List.filter_sublist).imp fun h he => h (Prod.mk.inj he).2
  · refine List.nodup_range.imp fun hne x hx y hy he => hne ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact (Prod.mk.inj he).1

/-! ### Decision of emptiness and acyclicity -/

/-- The matrix has no entry below `n`. -/
def isZero (n m : Nat) : Bool := Nat.beq (Nat.mod m (Nat.pow 2 (Nat.mul n n))) 0

theorem isZero_iff (m : Nat) :
    isZero n m = true ↔ ∀ i j, i < n → j < n → ent n m i j = false := by
  rw [isZero, Nat.beq_eq, show Nat.mod m (Nat.pow 2 (Nat.mul n n)) = m % 2 ^ (n * n) from rfl]
  constructor
  · intro h i j hi hj
    have hlt : i * n + j < n * n := by
      have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at this; omega
    have := Nat.testBit_mod_two_pow m (n * n) (i * n + j)
    rw [h] at this
    simpa [hlt, ent_eq] using this.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hx : x < n * n
    · have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with h0 | h0
                            · subst h0; simp at hx
                            · exact h0
      have h1 : x / n < n := Nat.div_lt_of_lt_mul hx
      have := h (x / n) (x % n) h1 (Nat.mod_lt _ hn)
      rw [ent_eq, Nat.mul_comm, Nat.div_add_mod] at this
      simp [this]
    · simp [hx]

/-- Emptiness is a comparison with zero. -/
def decEmpty (n : Nat) (r : Rel) [a : RelImpl n r] [b : Rel.Bdd n r] : Decidable (Rel.Empty r) :=
  decidable_of_iff (isZero n a.m = true) (by
    rw [isZero_iff]
    constructor
    · intro h i j hij
      have hb := b.bdd i j hij
      have := h i j hb.1 hb.2
      rw [(a.get i j hb.1 hb.2).2 hij] at this; cases this
    · intro h i j hi hj
      rw [Bool.eq_false_iff]; intro h'
      exact h i j ((a.get i j hi hj).1 h'))

theorem acyclic_iff_empty (r : Rel) : Rel.Acyclic r ↔ Rel.Empty (r ⁺ʳ ∩ Rel.id) :=
  ⟨fun h i j hij => by have : i = j := hij.2; subst this; exact h i hij.1, fun h i hi => h i i ⟨hi, rfl⟩⟩

def decAcyclic (n : Nat) (r : Rel) [RelImpl n r] [Rel.Bdd n r] : Decidable (Rel.Acyclic r) :=
  @decidable_of_iff _ _ (acyclic_iff_empty r).symm (decEmpty n _)

end Instances

end LeanSpv.Memory
