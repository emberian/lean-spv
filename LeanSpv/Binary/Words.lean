import LeanSpv.Core.Types

/-!
# Bytes and words

A SPIR-V binary is a stream of 32-bit words in either byte order; the magic number in word 0 tells
which. `bytesToWords` and `wordsToBytes` are mutually inverse on files whose size is a multiple
of four.
-/

namespace LeanSpv.Binary

open LeanSpv.Core (spirvMagic)

/-- Byte order of the words in a file. -/
inductive ByteOrder where
  | little
  | big
  deriving DecidableEq, Repr, Inhabited

/-- `spirvMagic` as it reads when the file has the opposite byte order. -/
def swappedMagic : UInt32 := 0x03022307

/-- The word stored as `b0 b1 b2 b3` (increasing addresses). -/
def ByteOrder.word : ByteOrder → UInt8 → UInt8 → UInt8 → UInt8 → UInt32
  | .little, b0, b1, b2, b3 =>
    b0.toUInt32 + b1.toUInt32 * 0x100 + b2.toUInt32 * 0x10000 + b3.toUInt32 * 0x1000000
  | .big, b0, b1, b2, b3 =>
    b3.toUInt32 + b2.toUInt32 * 0x100 + b1.toUInt32 * 0x10000 + b0.toUInt32 * 0x1000000

/-- The byte at address offset `i % 4` of the word `w`. -/
def ByteOrder.byte (e : ByteOrder) (w : UInt32) (i : Nat) : UInt8 :=
  match e, i % 4 with
  | .little, 0 | .big, 3 => w.toUInt8
  | .little, 1 | .big, 2 => (w / 0x100).toUInt8
  | .little, 2 | .big, 1 => (w / 0x10000).toUInt8
  | _, _ => (w / 0x1000000).toUInt8

/-- Read all complete words. Trailing bytes (`bs.size % 4` of them) are ignored; `decodeBytes`
refuses such files. -/
def bytesToWords (e : ByteOrder) (bs : ByteArray) : Array UInt32 :=
  Array.ofFn (n := bs.size / 4) fun i =>
    e.word (bs[4 * i.val]'(by omega)) (bs[4 * i.val + 1]'(by omega))
      (bs[4 * i.val + 2]'(by omega)) (bs[4 * i.val + 3]'(by omega))

def wordsToBytes (e : ByteOrder) (ws : Array UInt32) : ByteArray :=
  ⟨Array.ofFn (n := 4 * ws.size) fun i => e.byte (ws[i.val / 4]'(by omega)) i.val⟩

abbrev bytesToWordsLE := bytesToWords .little
abbrev wordsToBytesLE := wordsToBytes .little
abbrev bytesToWordsBE := bytesToWords .big
abbrev wordsToBytesBE := wordsToBytes .big

/-- Byte order of a file, from its first four bytes; `none` if they are not the magic number. -/
def detectByteOrder (bs : ByteArray) : Option ByteOrder :=
  if h : 4 ≤ bs.size then
    let w := ByteOrder.little.word bs[0] bs[1] bs[2] bs[3]
    if w = spirvMagic then some .little else if w = swappedMagic then some .big else none
  else none

@[simp] theorem size_bytesToWords (e : ByteOrder) (bs : ByteArray) :
    (bytesToWords e bs).size = bs.size / 4 := by simp [bytesToWords]

@[simp] theorem size_wordsToBytes (e : ByteOrder) (ws : Array UInt32) :
    (wordsToBytes e ws).size = 4 * ws.size := by simp [wordsToBytes, ByteArray.size]

theorem ByteOrder.word_bytes (e : ByteOrder) (w : UInt32) (k : Nat) :
    e.word (e.byte w (4 * k)) (e.byte w (4 * k + 1)) (e.byte w (4 * k + 2)) (e.byte w (4 * k + 3)) = w := by
  have h0 : 4 * k % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  have := w.toNat_lt
  apply UInt32.toNat_inj.mp
  cases e <;>
    simp [ByteOrder.word, ByteOrder.byte, h0, h1, h2, h3, UInt32.toNat_add, UInt32.toNat_mul,
      UInt32.toNat_div] <;> omega

theorem ByteOrder.byte_word (e : ByteOrder) (b0 b1 b2 b3 : UInt8) (i : Nat) :
    e.byte (e.word b0 b1 b2 b3) i =
      if i % 4 = 0 then b0 else if i % 4 = 1 then b1 else if i % 4 = 2 then b2 else b3 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  apply UInt8.toNat_inj.mp
  rcases hi with h | h | h | h <;> cases e <;>
    simp [ByteOrder.word, ByteOrder.byte, h, UInt32.toNat_add, UInt32.toNat_mul,
      UInt32.toNat_div] <;> omega

theorem bytesToWords_wordsToBytes (e : ByteOrder) (ws : Array UInt32) :
    bytesToWords e (wordsToBytes e ws) = ws := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have e0 : 4 * i / 4 = i := by omega
    have e1 : (4 * i + 1) / 4 = i := by omega
    have e2 : (4 * i + 2) / 4 = i := by omega
    have e3 : (4 * i + 3) / 4 = i := by omega
    simp only [bytesToWords, wordsToBytes, Array.getElem_ofFn, ByteArray.getElem_eq_getElem_data,
      e0, e1, e2, e3]
    exact e.word_bytes _ _

theorem wordsToBytes_bytesToWords (e : ByteOrder) (bs : ByteArray) (h : bs.size % 4 = 0) :
    wordsToBytes e (bytesToWords e bs) = bs := by
  apply ByteArray.ext
  apply Array.ext
  · have := size_wordsToBytes e (bytesToWords e bs)
    simp only [size_bytesToWords, ByteArray.size] at this h ⊢
    omega
  · intro i h1 h2
    simp only [bytesToWords, wordsToBytes, Array.getElem_ofFn, ByteOrder.byte_word,
      ByteArray.getElem_eq_getElem_data]
    split
    · congr 1; omega
    · split
      · congr 1; omega
      · split <;> (congr 1; omega)

theorem wordsToBytesLE_bytesToWordsLE (bs : ByteArray) (h : bs.size % 4 = 0) :
    wordsToBytesLE (bytesToWordsLE bs) = bs :=
  wordsToBytes_bytesToWords .little bs h

theorem wordsToBytes_injective (e : ByteOrder) {a b : Array UInt32}
    (h : wordsToBytes e a = wordsToBytes e b) : a = b := by
  rw [← bytesToWords_wordsToBytes e a, h, bytesToWords_wordsToBytes]

/-- Reading the first word in the other byte order gives the other magic number. -/
theorem swappedMagic_eq (b0 b1 b2 b3 : UInt8) :
    ByteOrder.little.word b0 b1 b2 b3 = swappedMagic ↔ ByteOrder.big.word b0 b1 b2 b3 = spirvMagic := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj]
  simp [ByteOrder.word, swappedMagic, spirvMagic, UInt32.toNat_add, UInt32.toNat_mul]
  omega

/-- `detectByteOrder` finds exactly the byte order in which word 0 is the magic number. -/
theorem detectByteOrder_eq_some (e : ByteOrder) (bs : ByteArray) :
    detectByteOrder bs = some e ↔ (bytesToWords e bs)[0]? = some spirvMagic := by
  unfold detectByteOrder
  by_cases h : 4 ≤ bs.size
  · have h0 : 0 < bs.size / 4 := by omega
    have hne : spirvMagic ≠ swappedMagic := by decide
    have key := swappedMagic_eq bs[0] bs[1] bs[2] bs[3]
    simp only [h, dite_true, bytesToWords, Array.getElem?_ofFn, h0, Option.some.injEq,
      Nat.mul_zero, Nat.zero_add]
    cases e
    · split <;> simp_all
    · rw [← key]
      split <;> simp_all
  · have h0 : ¬ 0 < bs.size / 4 := by omega
    simp [h, bytesToWords, h0]

#leanspv_verify_axioms bytesToWords_wordsToBytes
#leanspv_verify_axioms wordsToBytes_bytesToWords
#leanspv_verify_axioms wordsToBytesLE_bytesToWordsLE
#leanspv_verify_axioms detectByteOrder_eq_some

end LeanSpv.Binary
