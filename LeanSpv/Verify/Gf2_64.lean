import LeanSpv.Core.AxiomGate

/-!
# The field GF(2^64) (`LeanSpv.Verify.Gf2_64`)

A polynomial over GF(2) is a word: bit `n` is the coefficient of `X^n`, and addition is exclusive or. `polyMul` is the
product of two polynomials of degree below 64, coefficient by coefficient. `gfMul` is its remainder modulo
`X^64 + X^4 + X^3 + X + 1`, by long division, and `gfMul_unique` says that no other word is one.

The second part is about how shaders without a carry-less multiplication compute this: `clmulStep` adds the multiple of
`a` for one 4-bit digit of `b`, and `reduce` folds the high word back twice (`reduce_clmul`).
-/

namespace LeanSpv.Verify.Gf2_64

/-! ## Polynomials -/

/-- The sum of `f 0`, …, `f (n - 1)`. -/
def xorSum {w : Nat} (f : Nat → BitVec w) : Nat → BitVec w
  | 0 => 0
  | n + 1 => xorSum f n ^^^ f n

/-- `X^i a`. -/
def shifted (a : BitVec 64) (i : Nat) : BitVec 128 := a.setWidth 128 <<< i

/-- The product of two polynomials. -/
def polyMul (a b : BitVec 64) : BitVec 128 := xorSum (fun i => if b.getLsbD i then shifted a i else 0) 64

/-- `q (X^64 + X^4 + X^3 + X + 1)`. -/
def timesModulus (q : BitVec 64) : BitVec 128 :=
  shifted q 64 ^^^ shifted q 4 ^^^ shifted q 3 ^^^ shifted q 1 ^^^ shifted q 0

/-- One step of long division: cancel the coefficient of `X^(64 + i)`. -/
def divStep (x : BitVec 128) (i : Nat) : BitVec 128 := if x.getLsbD (64 + i) then x ^^^ timesModulus (BitVec.twoPow 64 i) else x

/-- The remainder modulo `X^64 + X^4 + X^3 + X + 1`: cancel the coefficients from `X^(63 + n)` down to `X^64`. -/
def divide (x : BitVec 128) : Nat → BitVec 128
  | 0 => x
  | n + 1 => divide (divStep x n) n

/-- **The product in GF(2^64)** = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1). -/
def gfMul (a b : BitVec 64) : BitVec 64 := (divide (polyMul a b) 64).setWidth 64

/-- `r` is the product of `a` and `b` modulo `X^64 + X^4 + X^3 + X + 1`. -/
def IsProduct (a b r : BitVec 64) : Prop := ∃ q, polyMul a b = timesModulus q ^^^ r.setWidth 128

/-! ### Coefficients -/

theorem getLsbD_xorSum {w : Nat} (f : Nat → BitVec w) (k : Nat) : ∀ n,
    (xorSum f n).getLsbD k = (List.range n).foldl (fun s i => s ^^ (f i).getLsbD k) false
  | 0 => by simp [xorSum]
  | n + 1 => by rw [xorSum, BitVec.getLsbD_xor, getLsbD_xorSum f k n, List.range_succ, List.foldl_append]; rfl

/-- **`polyMul` is the product of polynomials**: the coefficient of `X^k` is the sum of `b_i a_(k-i)`. -/
theorem coeff_polyMul (a b : BitVec 64) {k : Nat} (hk : k < 128) : (polyMul a b).getLsbD k =
    (List.range 64).foldl (fun s i => s ^^ (b.getLsbD i && (decide (i ≤ k) && a.getLsbD (k - i)))) false := by
  rw [polyMul, getLsbD_xorSum]
  refine congrArg (fun f => List.foldl f false (List.range 64)) (funext fun s => funext fun i => congrArg (s ^^ ·) ?_)
  by_cases hb : b.getLsbD i <;> simp only [hb, ite_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false]
  · simp only [shifted, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases hi : i ≤ k
    · simp only [hi, Nat.not_lt.mpr hi, show k - i < 128 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
    · simp only [hi, Nat.lt_of_not_le hi, decide_true, decide_false, Bool.not_true, Bool.false_and]
  · simp

/-! ### Linear maps -/

theorem shifted_xor (a b : BitVec 64) (i : Nat) : shifted (a ^^^ b) i = shifted a i ^^^ shifted b i := by
  simp only [shifted, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]

theorem timesModulus_xor (a b : BitVec 64) : timesModulus (a ^^^ b) = timesModulus a ^^^ timesModulus b := by
  simp only [timesModulus, shifted_xor]
  generalize shifted a 64 = a1, shifted a 4 = a2, shifted a 3 = a3, shifted a 1 = a4, shifted a 0 = a5,
    shifted b 64 = b1, shifted b 4 = b2, shifted b 3 = b3, shifted b 1 = b4, shifted b 0 = b5
  ac_rfl

theorem timesModulus_zero : timesModulus 0 = 0 := by decide +kernel

/-- The low `n` bits of a word. -/
def lowBits (x : BitVec 64) (n : Nat) : BitVec 64 := xorSum (fun i => if x.getLsbD i then BitVec.twoPow 64 i else 0) n

theorem getLsbD_lowBits (x : BitVec 64) (k : Nat) : ∀ n, (lowBits x n).getLsbD k = (decide (k < n) && x.getLsbD k)
  | 0 => by simp [lowBits, xorSum]
  | n + 1 => by
    have ih := getLsbD_lowBits x k n
    rw [lowBits] at ih ⊢
    rw [xorSum, BitVec.getLsbD_xor, ih]
    by_cases hk : k = n
    · subst hk
      by_cases hx : x.getLsbD k
      · have := BitVec.lt_of_getLsbD hx
        simp [hx, this]
      · simp [hx]
    · have h1 : (decide (k < n + 1)) = decide (k < n) := by simp; omega
      rw [h1]
      split <;> simp [BitVec.getLsbD_twoPow, Ne.symm hk]

theorem lowBits_all (x : BitVec 64) : lowBits x 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lowBits]; simp [hi]

/-- Two linear maps that agree on the powers of `X` are equal. -/
theorem linear_ext {w : Nat} {f g : BitVec 64 → BitVec w} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (h : (List.range 64).all fun i => f (BitVec.twoPow 64 i) == g (BitVec.twoPow 64 i)) (x : BitVec 64) : f x = g x := by
  have zero : ∀ {f : BitVec 64 → BitVec w}, (∀ a b, f (a ^^^ b) = f a ^^^ f b) → f 0 = 0 := by
    intro f hf
    have := hf 0 0
    rwa [BitVec.xor_self, BitVec.xor_self] at this
  have key : ∀ n, n ≤ 64 → f (lowBits x n) = g (lowBits x n) := by
    intro n
    induction n with
    | zero => intro _; exact (zero hf).trans (zero hg).symm
    | succ n ih =>
      intro hn
      have := ih (by omega)
      rw [lowBits] at this ⊢
      rw [xorSum, hf, hg, this]
      congr 1
      split
      · exact eq_of_beq (List.all_eq_true.mp h n (by simp; omega))
      · exact (zero hf).trans (zero hg).symm
  rw [← lowBits_all x]
  exact key 64 (Nat.le_refl _)

/-! ### Remainders -/

theorem divide_spec : ∀ (n : Nat) (x : BitVec 128), n ≤ 64 → (∀ k, 64 + n ≤ k → x.getLsbD k = false) →
    (∃ q, x = timesModulus q ^^^ divide x n) ∧ ∀ k, 64 ≤ k → (divide x n).getLsbD k = false
  | 0, x, _, h => ⟨⟨0, (BitVec.zero_xor (x := x)).symm.trans (congrArg (· ^^^ x) timesModulus_zero.symm)⟩, h⟩
  | n + 1, x, hn, h => by
    have h' : ∀ k, 64 + n ≤ k → (divStep x n).getLsbD k = false := by
      intro k hk
      have top : ∀ m, n ≤ m → (timesModulus (BitVec.twoPow 64 n)).getLsbD (64 + m) = decide (m = n) := by
        intro m hm
        rcases Nat.lt_or_ge m 64 with hm64 | hm64
        · simp only [timesModulus, shifted, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_twoPow, show ¬ 64 + m < 64 by omega, show 64 + m - 64 = m by omega, show ¬ n = 64 + m - 4 by omega,
            show ¬ n = 64 + m - 3 by omega, show ¬ n = 64 + m - 1 by omega, show ¬ n = 64 + m - 0 by omega,
            show n < 64 by omega, show 64 + m < 128 by omega, show m < 128 by omega, decide_true, decide_false,
            Bool.and_false, Bool.xor_false, Bool.not_false, Bool.true_and, eq_comm (a := n)]
        · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
          simp; omega
      rw [divStep]
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · split
        · rename_i hb; rw [BitVec.getLsbD_xor, hb, top n (Nat.le_refl _)]; simp
        · rename_i hb; simpa using hb
      · have h1 := h k (by omega)
        split
        · rw [BitVec.getLsbD_xor, h1, show k = 64 + (k - 64) by omega, top (k - 64) (by omega)]
          simp; omega
        · exact h1
    obtain ⟨⟨q, hq⟩, h2⟩ := divide_spec n (divStep x n) (by omega) h'
    refine ⟨?_, h2⟩
    show ∃ q, x = timesModulus q ^^^ divide (divStep x n) n
    by_cases hb : x.getLsbD (64 + n)
    · refine ⟨q ^^^ BitVec.twoPow 64 n, ?_⟩
      have : divStep x n = x ^^^ timesModulus (BitVec.twoPow 64 n) := by rw [divStep, ite_eq_left hb]
      rw [timesModulus_xor, show ∀ a b c : BitVec 128, a ^^^ b ^^^ c = (a ^^^ c) ^^^ b by intros; ac_rfl, ← hq, this,
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · have : divStep x n = x := by rw [divStep, ite_eq_right hb]
      rw [this] at hq ⊢
      exact ⟨q, hq⟩

theorem gfMul_isProduct (a b : BitVec 64) : IsProduct a b (gfMul a b) := by
  obtain ⟨⟨q, hq⟩, h⟩ := divide_spec 64 (polyMul a b) (Nat.le_refl _) fun k hk => BitVec.getLsbD_of_ge _ _ hk
  refine ⟨q, hq.trans (congrArg _ (BitVec.eq_of_getLsbD_eq fun i hi => ?_))⟩
  rw [gfMul, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · simp [h64, hi]
  · simp [h i (by omega)]

theorem xor_eq_xor {w : Nat} {a b c d : BitVec w} (h : a ^^^ b = c ^^^ d) : a ^^^ c = b ^^^ d := by
  have h1 : (a ^^^ b) ^^^ (b ^^^ c) = (c ^^^ d) ^^^ (b ^^^ c) := by rw [h]
  rw [show (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c ^^^ (b ^^^ b) by ac_rfl,
    show (c ^^^ d) ^^^ (b ^^^ c) = b ^^^ d ^^^ (c ^^^ c) by ac_rfl, BitVec.xor_self, BitVec.xor_self, BitVec.xor_zero,
    BitVec.xor_zero] at h1
  exact h1

/-- **The remainder is unique**, so `gfMul a b` is the only word with `IsProduct a b`. -/
theorem gfMul_unique {a b r : BitVec 64} (h : IsProduct a b r) : r = gfMul a b := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := gfMul_isProduct a b
  have h1 := xor_eq_xor (hq.symm.trans hq')
  rw [← timesModulus_xor] at h1
  -- a multiple of the modulus without high coefficients is 0
  have hd : q ^^^ q' = 0 := by
    generalize q ^^^ q' = d at h1
    have hi : ∀ k, k < 64 → d.getLsbD k = (d.getLsbD (60 + k) ^^ d.getLsbD (61 + k) ^^ d.getLsbD (63 + k)) := by
      intro k hk
      have h2 := congrArg (·.getLsbD (64 + k)) h1
      simp only [timesModulus, shifted, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at h2
      simp only [show 64 + k < 128 by omega, show ¬ 64 + k < 64 by omega, show ¬ 64 + k < 4 by omega,
        show ¬ 64 + k < 3 by omega, show ¬ 64 + k < 1 by omega, show 64 + k - 64 = k by omega, show k < 128 by omega,
        show 64 + k - 4 = 60 + k by omega, show 64 + k - 3 = 61 + k by omega, show 64 + k - 1 = 63 + k by omega,
        show 60 + k < 128 by omega, show 61 + k < 128 by omega, show 63 + k < 128 by omega, show ¬ 64 + k < 0 by omega,
        Nat.sub_zero, decide_true, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_of_ge _ _ (show 64 ≤ 64 + k by omega),
        Bool.xor_false] at h2
      revert h2
      cases d.getLsbD k <;> cases d.getLsbD (60 + k) <;> cases d.getLsbD (61 + k) <;> cases d.getLsbD (63 + k) <;> simp
    have big : ∀ k, 4 ≤ k → d.getLsbD k = false := by
      intro k hk
      by_cases h64 : k < 64
      · rw [hi k h64, BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
        rfl
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [hi k hk, big _ (by omega), big _ (by omega), big _ (by omega)]
    simp
  have h2 : (r ^^^ gfMul a b).setWidth 128 = 0 := by rw [BitVec.setWidth_xor, ← h1, hd, timesModulus_zero]
  have h3 : r ^^^ gfMul a b = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := congrArg (·.getLsbD k) h2
    simpa [BitVec.getLsbD_setWidth, show k < 128 by omega] using this
  exact BitVec.xor_eq_zero_iff.mp h3

/-! ## Products without a carry-less multiplication

The definitions repeat the shader's expressions; `s` is the position of the digit. -/

/-- All ones if bit 0 of `x` is set, otherwise 0. -/
def maskOf (x : BitVec 32) : BitVec 64 := 0 - (x &&& 1).setWidth 64

/-- Bits `s` to `s + 31` of `b`. -/
def window (b : BitVec 64) (s : Nat) : BitVec 32 := (b >>> s).setWidth 32

/-- Low and high word of `a` times the digit of `b` at `s`. -/
def digitLow (a b : BitVec 64) (s : Nat) : BitVec 64 :=
  (a &&& maskOf (window b s)) ^^^ ((a <<< 1) &&& maskOf ((window b s &&& 15) >>> 1)) ^^^
    ((a <<< 2) &&& maskOf ((window b s &&& 15) >>> 2)) ^^^ ((a <<< 3) &&& maskOf ((window b s &&& 15) >>> 3))
def digitHigh (a b : BitVec 64) (s : Nat) : BitVec 64 :=
  ((a >>> 63) &&& maskOf ((window b s &&& 15) >>> 1)) ^^^ ((a >>> 62) &&& maskOf ((window b s &&& 15) >>> 2)) ^^^
    ((a >>> 61) &&& maskOf ((window b s &&& 15) >>> 3))

/-- Add the product with one digit to the words `hi`, `lo`. A shift by 64 would be undefined, so digit 0 is apart. -/
def nextHigh (a b hi : BitVec 64) (s : Nat) : BitVec 64 :=
  if s = 0 then hi ^^^ digitHigh a b s else hi ^^^ ((digitHigh a b s <<< s) ||| (digitLow a b s >>> (64 - s)))
def nextLow (a b lo : BitVec 64) (s : Nat) : BitVec 64 :=
  if s = 0 then lo ^^^ digitLow a b s else lo ^^^ (digitLow a b s <<< s)

/-- The words after `n` digits. -/
def high (a b : BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => nextHigh a b (high a b n) (4 * n)
def low (a b : BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => nextLow a b (low a b n) (4 * n)

/-- `X^4 + X^3 + X + 1` times `x`, without the overflow. -/
def foldBack (x : BitVec 64) : BitVec 64 := (x <<< 4) ^^^ (x <<< 3) ^^^ (x <<< 1) ^^^ x
/-- The overflow. -/
def overflow (x : BitVec 64) : BitVec 64 := (x >>> 60) ^^^ (x >>> 61) ^^^ (x >>> 63)
def reduce (lo hi : BitVec 64) : BitVec 64 := lo ^^^ foldBack hi ^^^ foldBack (overflow hi)

theorem maskOf_and (x : BitVec 64) (y : BitVec 32) : x &&& maskOf y = if y.getLsbD 0 then x else 0 := by
  have h : y &&& 1 = if y.getLsbD 0 then 1 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    cases i with
    | zero => cases y.getLsbD 0 <;> simp
    | succ i => cases y.getLsbD 0 <;> simp [BitVec.getLsbD_one]
  rw [maskOf, h]
  split
  · rw [show (0 : BitVec 64) - (1 : BitVec 32).setWidth 64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  · rw [show (0 : BitVec 64) - (0 : BitVec 32).setWidth 64 = 0 by decide]; exact BitVec.and_zero

theorem window_bit (b : BitVec 64) (s : Nat) : (window b s).getLsbD 0 = b.getLsbD s := by
  simp [window]

theorem digit_bit (b : BitVec 64) (s : Nat) {i : Nat} (hi : i < 4) :
    ((window b s &&& 15) >>> i).getLsbD 0 = b.getLsbD (s + i) := by
  have h15 : ∀ i : Fin 4, (15 : BitVec 32).getLsbD i = true := by decide
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero, BitVec.getLsbD_and, h15 ⟨i, hi⟩, Bool.and_true, window,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp [show i < 32 by omega]

theorem zero_shl {w : Nat} (n : Nat) : (0 : BitVec w) <<< n = 0 := BitVec.zero_shiftLeft n

/-- Shifting a double word by less than a word. -/
theorem append_shl (h l : BitVec 64) {s : Nat} (h0 : 0 < s) (h1 : s < 64) :
    (h ++ l : BitVec 128) <<< s = ((h <<< s) ||| (l >>> (64 - s))) ++ (l <<< s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  by_cases h2 : i < 64
  · by_cases h3 : i < s
    · simp [h2, h3]
    · simp only [h2, h3, hi, show i - s < 64 by omega, decide_true, decide_false, ite_true]
  · by_cases h3 : i - 64 < s
    · simp only [h2, h3, hi, show ¬ i < s by omega, show i - s < 64 by omega, show 64 - s + (i - 64) = i - s by omega,
        show i - 64 < 64 by omega, decide_true, decide_false, ite_true, ite_false, Bool.not_true,
        Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and]
    · simp only [h2, h3, hi, show ¬ i < s by omega, show ¬ i - s < 64 by omega, show i - 64 < 64 by omega,
        show i - s - 64 = i - 64 - s by omega, BitVec.getLsbD_of_ge l (64 - s + (i - 64)) (by omega), decide_true, decide_false,
        ite_false, Bool.not_false, Bool.true_and, Bool.or_false]

theorem shifted_zero (a : BitVec 64) : shifted a 0 = (0 : BitVec 64) ++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [shifted, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, BitVec.getLsbD_of_ge a i (by omega)]

theorem shifted_append (a : BitVec 64) {i : Nat} (h0 : 0 < i) (h1 : i < 64) :
    shifted a i = (a >>> (64 - i)) ++ (a <<< i) := by
  have h : shifted a i = shifted a 0 <<< i := by simp [shifted]
  rw [h, shifted_zero, append_shl 0 a h0 h1, zero_shl]
  exact congrArg (· ++ _) BitVec.zero_or

theorem append_ite (c : Bool) (h l : BitVec 64) : (if c then h else 0) ++ (if c then l else 0) =
    if c then (h ++ l : BitVec 128) else 0 := by
  cases c
  · exact (by decide : (0 : BitVec 64) ++ (0 : BitVec 64) = (0 : BitVec 128))
  · rfl

/-- The two words of a digit's product. -/
theorem digit_product (a b : BitVec 64) (s : Nat) : digitHigh a b s ++ digitLow a b s =
    xorSum (fun i => if b.getLsbD (s + i) then shifted a i else 0) 4 := by
  have z : ∀ x : BitVec 64, (0 : BitVec 64) ^^^ x = x := fun x => BitVec.zero_xor
  have h0 : digitHigh a b s = 0 ^^^ digitHigh a b s := (z _).symm
  rw [h0]
  simp only [digitHigh, digitLow, maskOf_and, window_bit, digit_bit b s (show 1 < 4 by omega),
    digit_bit b s (show 2 < 4 by omega), digit_bit b s (show 3 < 4 by omega), xorSum, ← BitVec.xor_append,
    append_ite, ← BitVec.xor_assoc]
  rw [shifted_append a (i := 1) (by omega) (by omega), shifted_append a (i := 2) (by omega) (by omega),
    shifted_append a (i := 3) (by omega) (by omega), shifted_zero]
  have e : (0 : BitVec 64) ++ (if b.getLsbD s then a else 0) = if b.getLsbD (s + 0) then (0 : BitVec 64) ++ a else 0 := by
    simp only [Nat.add_zero, ← append_ite]
    cases b.getLsbD s <;> rfl
  rw [e]
  exact congrArg (· ^^^ _ ^^^ _ ^^^ _) BitVec.zero_xor.symm

theorem shifted_shl (a : BitVec 64) (i s : Nat) : shifted a i <<< s = shifted a (s + i) := by
  rw [shifted, shifted, ← BitVec.shiftLeft_add, Nat.add_comm]

theorem xorSum_shl (f : Nat → BitVec 128) (s : Nat) : ∀ n, xorSum f n <<< s = xorSum (fun i => f i <<< s) n
  | 0 => zero_shl s
  | n + 1 => by rw [xorSum, BitVec.shiftLeft_xor_distrib, xorSum_shl f s n, xorSum]

theorem xorSum_add {w : Nat} (f : Nat → BitVec w) (m : Nat) : ∀ n, xorSum f (m + n) = xorSum f m ^^^ xorSum (fun i => f (m + i)) n
  | 0 => BitVec.xor_zero.symm
  | n + 1 => by rw [← Nat.add_assoc, xorSum, xorSum_add f m n, xorSum, BitVec.xor_assoc]

theorem step_append (a b hi lo : BitVec 64) {s : Nat} (hs : s < 64) : nextHigh a b hi s ++ nextLow a b lo s =
    (hi ++ lo) ^^^ (digitHigh a b s ++ digitLow a b s) <<< s := by
  rw [nextHigh, nextLow]
  split
  · rename_i h
    rw [h, BitVec.shiftLeft_zero, BitVec.xor_append]
  · rw [append_shl _ _ (by omega) hs, BitVec.xor_append]

/-- **`n` digits give the product with the low `4 n` bits of `b`.** -/
theorem clmul_digits (a b : BitVec 64) : ∀ n, n ≤ 16 →
    high a b n ++ low a b n = xorSum (fun i => if b.getLsbD i then shifted a i else 0) (4 * n)
  | 0, _ => (by decide : (0 : BitVec 64) ++ (0 : BitVec 64) = (0 : BitVec 128))
  | n + 1, h => by
    rw [high, low, step_append a b _ _ (by omega), clmul_digits a b n (by omega), digit_product, xorSum_shl, Nat.mul_succ,
      xorSum_add]
    congr 2
    funext i
    split
    · rw [shifted_shl]
    · exact zero_shl _

theorem foldBack_xor (a b : BitVec 64) : foldBack (a ^^^ b) = foldBack a ^^^ foldBack b := by
  simp only [foldBack, BitVec.shiftLeft_xor_distrib]; ac_rfl
theorem overflow_xor (a b : BitVec 64) : overflow (a ^^^ b) = overflow a ^^^ overflow b := by
  simp only [overflow, BitVec.ushiftRight_xor_distrib]; ac_rfl

/-- `X^64 x` is congruent to what `reduce` adds for the high word `x`. -/
theorem high_word (x : BitVec 64) : shifted x 64 =
    timesModulus (x ^^^ overflow x) ^^^ (foldBack x ^^^ foldBack (overflow x)).setWidth 128 := by
  refine linear_ext (f := fun x => shifted x 64)
    (g := fun x => timesModulus (x ^^^ overflow x) ^^^ (foldBack x ^^^ foldBack (overflow x)).setWidth 128)
    (fun a b => shifted_xor a b 64) (fun a b => ?_) (by decide +kernel) x
  simp only [overflow_xor, foldBack_xor, timesModulus_xor, BitVec.setWidth_xor]
  generalize timesModulus a = a1, timesModulus b = b1, timesModulus (overflow a) = a2, timesModulus (overflow b) = b2,
    (foldBack a).setWidth 128 = a3, (foldBack b).setWidth 128 = b3, (foldBack (overflow a)).setWidth 128 = a4,
    (foldBack (overflow b)).setWidth 128 = b4
  ac_rfl

theorem append_eq (h l : BitVec 64) : (h ++ l : BitVec 128) = shifted h 64 ^^^ l.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [shifted, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h2 : i < 64
  · simp [h2, hi]
  · simp [h2, hi, show i - 64 < 128 by omega, BitVec.getLsbD_of_ge l i (by omega)]

/-- **The shader's product is the product of the field.** -/
theorem reduce_clmul (a b : BitVec 64) : reduce (low a b 16) (high a b 16) = gfMul a b := by
  apply gfMul_unique
  refine ⟨high a b 16 ^^^ overflow (high a b 16), ?_⟩
  rw [polyMul, ← clmul_digits a b 16 (Nat.le_refl _), append_eq, high_word, reduce]
  simp only [BitVec.setWidth_xor]
  ac_rfl

#leanspv_verify_axioms coeff_polyMul
#leanspv_verify_axioms gfMul_isProduct
#leanspv_verify_axioms gfMul_unique
#leanspv_verify_axioms reduce_clmul

end LeanSpv.Verify.Gf2_64
