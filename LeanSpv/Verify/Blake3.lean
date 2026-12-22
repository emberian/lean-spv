import LeanSpv.Core.AxiomGate

/-!
# The BLAKE3 compression function (`LeanSpv.Verify.Blake3`)

Written after §2.2 of the BLAKE3 specification (O'Connor, Aumasson, Neves, Wilcox-O'Hearn). The state and the message
block are lists of 16 words.
-/

namespace LeanSpv.Verify.Blake3

abbrev Words := List (BitVec 32)

def word (l : Words) (i : Nat) : BitVec 32 := l.getD i 0

/-- The first four words of the initialization vector, which is that of SHA-256. -/
def iv4 : Words := [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
def iv : Words := iv4 ++ [0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- The quarter-round `G` on the words `a`, `b`, `c`, `d` of the state with two words of the message. -/
def quarter (s : Words) (a b c d : Nat) (x y : BitVec 32) : Words :=
  let va := word s a + word s b + x
  let vd := (word s d ^^^ va).rotateRight 16
  let vc := word s c + vd
  let vb := (word s b ^^^ vc).rotateRight 12
  let va := va + vb + y
  let vd := (vd ^^^ va).rotateRight 8
  let vc := vc + vd
  let vb := (vb ^^^ vc).rotateRight 7
  (((s.set a va).set b vb).set c vc).set d vd

/-- `G` on the four columns, then on the four diagonals. -/
def round (s m : Words) : Words :=
  let s := quarter s 0 4 8 12 (word m 0) (word m 1)
  let s := quarter s 1 5 9 13 (word m 2) (word m 3)
  let s := quarter s 2 6 10 14 (word m 4) (word m 5)
  let s := quarter s 3 7 11 15 (word m 6) (word m 7)
  let s := quarter s 0 5 10 15 (word m 8) (word m 9)
  let s := quarter s 1 6 11 12 (word m 10) (word m 11)
  let s := quarter s 2 7 8 13 (word m 12) (word m 13)
  quarter s 3 4 9 14 (word m 14) (word m 15)

/-- The permutation of the message between rounds. -/
def permute (m : Words) : Words := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].map (word m)

/-- The message as round `r` uses it. -/
def schedule (m : Words) : Nat → Words
  | 0 => m
  | r + 1 => permute (schedule m r)

/-- The state after `n` rounds. -/
def rounds (s m : Words) : Nat → Words
  | 0 => s
  | n + 1 => round (rounds s m n) (schedule m n)

/-- The state before the first round. -/
def initial (cv : Words) (counterLow counterHigh blockLen flags : BitVec 32) : Words :=
  cv ++ iv4 ++ [counterLow, counterHigh, blockLen, flags]

/-- What the state is turned into at the end. The first half is the new chaining value. -/
def feedForward (cv s : Words) : Words :=
  (List.range 8).map (fun i => word s i ^^^ word s (i + 8)) ++ (List.range 8).map fun i => word s (i + 8) ^^^ word cv i

/-- **The compression function**, with its full output of 16 words. -/
def compress (cv block : Words) (counterLow counterHigh blockLen flags : BitVec 32) : Words :=
  feedForward cv (rounds (initial cv counterLow counterHigh blockLen flags) block 7)

/-- The hash of the empty string, `af1349b9 f5f9a1a6 a0404dea 36dcc949 9bcb25c9 adc112b7 cc9a93ca e41f3262` in the
byte order of the specification's test vectors: one compression with the flags `CHUNK_START`, `CHUNK_END` and `ROOT`. -/
theorem empty_hash : (compress iv (List.replicate 16 0) 0 0 0 11).take 8 =
    [0xb94913af, 0xa6a1f9f5, 0xea4d40a0, 0x49c9dc36, 0xc925cb9b, 0xb712c1ad, 0xca939acc, 0x62321fe4] := by decide +kernel

theorem quarter_length (s : Words) (a b c d : Nat) (x y : BitVec 32) : (quarter s a b c d x y).length = s.length := by
  simp only [quarter, List.length_set]
theorem round_length (s m : Words) : (round s m).length = s.length := by simp only [round, quarter_length]
theorem rounds_length (s m : Words) : ∀ n, (rounds s m n).length = s.length
  | 0 => rfl
  | n + 1 => by rw [rounds, round_length, rounds_length s m n]

#leanspv_verify_axioms empty_hash

end LeanSpv.Verify.Blake3
