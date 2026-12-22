/-!
# Relational algebra for axiomatic memory models (`LeanSpv.Memory.Relations`)

The Alloy / herd operators used by `vendor/khronos/spirv.als` and `vendor/dat3m/vulkan-common.cat`,
over sets and relations of event indices (`Nat`).

| Here            | `spirv.als`        | `.cat`       |
|-----------------|--------------------|--------------|
| `r ∪ s`         | `r + s`            | `r \| s`     |
| `r ∩ s`         | `r & s`            | `r & s`      |
| `r \ s`         | `r - s`            | `r \ s`      |
| `r ⨾ s`         | `r . s`            | `r; s`       |
| `r ⁻¹ʳ`         | `~r`               | `r^-1`       |
| `r ⁺ʳ`          | `^r`               | `r+`         |
| `⟦s⟧`           | `stor[s]`          | `[s]`        |
| `s ×ˢ t`        | `s -> t`           | `s * t`      |
| `rc r`          | `rc[r]`            | `r?`         |
| `rai r`         | `rai[r]`           | `r \| r^-1`  |
| `imm r`         | `imm[r]`           | `imm(r)`     |
| `twoplus r`     | `twoplus[r]`       | `r; r+`      |
-/

namespace LeanSpv.Memory

/-- A set of events, identified by their index in the execution. -/
def ESet := Nat → Prop

/-- A binary relation on events. -/
def Rel := Nat → Nat → Prop

namespace ESet

instance : Union ESet := ⟨fun s t i => s i ∨ t i⟩
instance : Inter ESet := ⟨fun s t i => s i ∧ t i⟩
instance : SDiff ESet := ⟨fun s t i => s i ∧ ¬ t i⟩

@[simp] theorem union_apply (s t : ESet) (i : Nat) : (s ∪ t) i ↔ s i ∨ t i := Iff.rfl
@[simp] theorem inter_apply (s t : ESet) (i : Nat) : (s ∩ t) i ↔ s i ∧ t i := Iff.rfl
@[simp] theorem sdiff_apply (s t : ESet) (i : Nat) : (s \ t) i ↔ s i ∧ ¬ t i := Iff.rfl

end ESet

namespace Rel

instance : Union Rel := ⟨fun r s i j => r i j ∨ s i j⟩
instance : Inter Rel := ⟨fun r s i j => r i j ∧ s i j⟩
instance : SDiff Rel := ⟨fun r s i j => r i j ∧ ¬ s i j⟩

/-- Identity relation (`iden`). -/
def id : Rel := fun i j => i = j

/-- Relational composition. -/
def comp (r s : Rel) : Rel := fun i j => ∃ k, r i k ∧ s k j

/-- Converse. -/
def inv (r : Rel) : Rel := fun i j => r j i

/-- Transitive closure. -/
def plus (r : Rel) : Rel := fun i j => Relation.TransGen r i j

/-- `stor[s]`: the identity restricted to `s`. -/
def stor (s : ESet) : Rel := fun i j => i = j ∧ s i

/-- Cartesian product `s -> t`. -/
def cross (s t : ESet) : Rel := fun i j => s i ∧ t j

end Rel

@[inherit_doc] scoped infixr:75 " ⨾ " => Rel.comp
@[inherit_doc] scoped postfix:max " ⁻¹ʳ" => Rel.inv
@[inherit_doc] scoped postfix:max " ⁺ʳ" => Rel.plus
@[inherit_doc] scoped notation "⟦" s "⟧" => Rel.stor s
@[inherit_doc] scoped infix:72 " ×ˢ " => Rel.cross

namespace Rel

/-- Reflexive closure `rc[r]`. -/
def rc (r : Rel) : Rel := r ∪ id

/-- Relation and inverse `rai[r]`. -/
def rai (r : Rel) : Rel := r ∪ r ⁻¹ʳ

/-- Chains of at least two hops. -/
def twoplus (r : Rel) : Rel := r ⨾ r ⁺ʳ

/-- Immediate steps of a transitive relation. -/
def imm (r : Rel) : Rel := r \ twoplus r

/-- Reflexive transitive closure `*r`. -/
def star (r : Rel) : Rel := rc (r ⁺ʳ)

/-- No pair is related. -/
def Empty (r : Rel) : Prop := ∀ i j, ¬ r i j

/-- `is_acyclic[r]`. -/
def Acyclic (r : Rel) : Prop := ∀ i, ¬ (r ⁺ʳ) i i

/-- Inclusion of relations. -/
def Sub (r s : Rel) : Prop := ∀ i j, r i j → s i j

@[simp] theorem union_apply (r s : Rel) (i j : Nat) : (r ∪ s) i j ↔ r i j ∨ s i j := Iff.rfl
@[simp] theorem inter_apply (r s : Rel) (i j : Nat) : (r ∩ s) i j ↔ r i j ∧ s i j := Iff.rfl
@[simp] theorem sdiff_apply (r s : Rel) (i j : Nat) : (r \ s) i j ↔ r i j ∧ ¬ s i j := Iff.rfl
@[simp] theorem id_apply (i j : Nat) : Rel.id i j ↔ i = j := Iff.rfl
@[simp] theorem inv_apply (r : Rel) (i j : Nat) : (r ⁻¹ʳ) i j ↔ r j i := Iff.rfl
@[simp] theorem stor_apply (s : ESet) (i j : Nat) : ⟦s⟧ i j ↔ i = j ∧ s i := Iff.rfl
@[simp] theorem cross_apply (s t : ESet) (i j : Nat) : (s ×ˢ t) i j ↔ s i ∧ t j := Iff.rfl
@[simp] theorem rc_apply (r : Rel) (i j : Nat) : rc r i j ↔ r i j ∨ i = j := Iff.rfl
@[simp] theorem rai_apply (r : Rel) (i j : Nat) : rai r i j ↔ r i j ∨ r j i := Iff.rfl
theorem comp_apply (r s : Rel) (i j : Nat) : (r ⨾ s) i j ↔ ∃ k, r i k ∧ s k j := Iff.rfl

@[simp] theorem stor_comp (s : ESet) (r : Rel) (i j : Nat) : (⟦s⟧ ⨾ r) i j ↔ s i ∧ r i j := by
  constructor
  · rintro ⟨k, ⟨rfl, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨i, ⟨rfl, h⟩, h'⟩

@[simp] theorem comp_stor (s : ESet) (r : Rel) (i j : Nat) : (r ⨾ ⟦s⟧) i j ↔ r i j ∧ s j := by
  constructor
  · rintro ⟨k, h, ⟨rfl, h'⟩⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨j, h, ⟨rfl, h'⟩⟩

theorem comp_intro {r s : Rel} {i j : Nat} (k : Nat) (h : r i k) (h' : s k j) : (r ⨾ s) i j :=
  ⟨k, h, h'⟩

theorem plus_single {r : Rel} {i j : Nat} (h : r i j) : (r ⁺ʳ) i j := .single h

theorem plus_trans {r : Rel} {i j k : Nat} (h : (r ⁺ʳ) i j) (h' : (r ⁺ʳ) j k) : (r ⁺ʳ) i k :=
  Relation.TransGen.trans h h'

theorem plus_mono {r s : Rel} (h : Sub r s) : Sub (r ⁺ʳ) (s ⁺ʳ) := by
  intro i j hij
  induction hij with
  | single h1 => exact .single (h _ _ h1)
  | tail _ h1 ih => exact .tail ih (h _ _ h1)

theorem Acyclic.mono {r s : Rel} (h : Sub r s) (hs : Acyclic s) : Acyclic r :=
  fun i hi => hs i (plus_mono h _ _ hi)

theorem Acyclic.irrefl {r : Rel} (h : Acyclic r) (i : Nat) : ¬ r i i :=
  fun hi => h i (.single hi)

theorem Acyclic.not_two {r : Rel} (h : Acyclic r) {i j : Nat} (h1 : r i j) (h2 : r j i) : False :=
  h i (.tail (.single h1) h2)

theorem Acyclic.not_three {r : Rel} (h : Acyclic r) {i j k : Nat}
    (h1 : r i j) (h2 : r j k) (h3 : r k i) : False :=
  h i (.tail (.tail (.single h1) h2) h3)

end Rel

end LeanSpv.Memory
