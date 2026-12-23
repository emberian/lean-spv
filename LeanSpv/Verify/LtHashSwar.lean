import LeanSpv.Core.AxiomGate

/-!
# Two 16-bit additions in one word (`LeanSpv.Verify.LtHashSwar`)

The LtHash shaders keep two 16-bit integers in a word and add them with masks.
-/

namespace LeanSpv.Verify.LtHashReduce

/-- The shader's addition of two words as pairs of 16-bit integers. -/
def swar (a x : BitVec 32) : BitVec 32 := ((a &&& 4294901760#32) + (x &&& 4294901760#32)) ||| ((a + x) &&& 65535#32)

/-- The 16-bit integers in a word. -/
def low (a : BitVec 32) : BitVec 16 := a.setWidth 16
def high (a : BitVec 32) : BitVec 16 := (a >>> 16).setWidth 16

/-- **The masked addition adds the halves independently.** -/
theorem swar_halves (a b : BitVec 32) : low (swar a b) = low a + low b ∧ high (swar a b) = high a + high b := by
  have nat : ∀ h l : BitVec 16, (h ++ l).toNat = h.toNat * 65536 + l.toNat := by
    intro h l
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt l.isLt, Nat.shiftLeft_eq]
  have hi : ∀ a : BitVec 32, (high a).toNat = a.toNat / 65536 := by
    intro a
    have := a.isLt
    simp only [high, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have lo : ∀ a : BitVec 32, (low a).toNat = a.toNat % 65536 := fun a => BitVec.toNat_setWidth ..
  have split : ∀ a : BitVec 32, a = high a ++ low a := by
    intro a
    apply BitVec.eq_of_toNat_eq
    rw [nat, hi, lo]; omega
  have join : ∀ h l : BitVec 16, high (h ++ l) = h ∧ low (h ++ l) = l := by
    intro h l
    have := l.isLt
    exact ⟨BitVec.eq_of_toNat_eq (by rw [hi, nat]; omega), BitVec.eq_of_toNat_eq (by rw [lo, nat]; omega)⟩
  have m1 : ∀ a : BitVec 32, a &&& 4294901760#32 = high a ++ 0#16 := by
    intro a
    conv => lhs; rw [split a, show (4294901760#32) = BitVec.allOnes 16 ++ 0#16 by decide]
    rw [BitVec.and_append, BitVec.and_allOnes, BitVec.and_zero]
  have m2 : ∀ a : BitVec 32, a &&& 65535#32 = 0#16 ++ low a := by
    intro a
    conv => lhs; rw [split a, show (65535#32) = 0#16 ++ BitVec.allOnes 16 by decide]
    rw [BitVec.and_append, BitVec.and_allOnes, BitVec.and_zero]
  have e1 : (high a ++ 0#16) + (high b ++ 0#16) = (high a + high b) ++ 0#16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, nat, nat, nat, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have e2 : low (a + b) = low a + low b := BitVec.setWidth_add a b (by omega)
  have : swar a b = (high a + high b) ++ (low a + low b) := by
    rw [swar, m1, m1, m2, e1, e2, BitVec.or_append]
    simp
  rw [this]
  exact ⟨(join _ _).2, (join _ _).1⟩

#leanspv_verify_axioms swar_halves

end LeanSpv.Verify.LtHashReduce
