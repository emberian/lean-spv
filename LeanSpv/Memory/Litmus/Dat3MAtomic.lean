import LeanSpv.Memory.Litmus.Notation

/-!
# Dat3M atomic spin-loop tests

`vendor/dat3m/litmus/N_simple.litmus`: two threads of one subgroup spin on one word with relaxed
workgroup-scope atomics. `bne r, k, L` leaves the loop when `r ≠ k`. The upstream condition is `0==0`
(any terminating run), so for each test one terminating run is shown consistent and race-free; the
`#tooth` tests are runs of the same program that atomicity, coherence or the absence of a source forbids.
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core

/-- `rmw.atom.wg.sc0 r, Mem0, v` reading `r`: an atomic exchange. -/
def xchg (r v : UInt64) : Instr := rmw .workgroup (sc0 0) r v
/-- `st.atom.wg.sc0 Mem0, v`. -/
def sta (v : UInt64) : Instr := stAtom .workgroup (sc0 0) v
/-- `ld.atom.wg.sc0 r, Mem0` returning `v`. -/
def lda (v : UInt64) : Instr := ldAtom .workgroup (sc0 0) v
/-- The two threads. -/
def two' (p q : List Instr) := [(P 0 0 (lane := 0), p), (P 0 0 (lane := 1), q)]

/-- `0_simple`: P0 exchanges 1 until it reads non-0; P1 exchanges 0 until it reads non-1, then stores 0. -/
litmus simple0 : Allowed (run (two' [xchg 0 one, xchg one one] [xchg one 0, xchg 0 0, sta 0])
  [ini, frm 0, frm 1, frm 2, no] [0, 1, 2, 3, 4])

/-- `1_simple`: P0 exchanges 1 until it reads non-0; P1 exchanges 0 until it reads non-1. -/
litmus simple1 : Allowed (run (two' [xchg 0 one, xchg one one] [xchg 0 0]) [frm 2, frm 0, ini] [2, 0, 1])
/-- After P0's first exchange only a reset by P1 could show it 0 again, but P1 has read 0, not 1. -/
#tooth simple1_atomicity : Forbidden (run (two' [xchg 0 one, xchg 0 one] [xchg 0 0]))

/-- `2_simple`: P0 exchanges 0, P1 exchanges 1, each until it reads non-0. -/
litmus simple2 : Allowed (run (two' [xchg one 0] [xchg 0 one, xchg 0 one, xchg one one])
  [frm 1, ini, frm 0, frm 2] [1, 0, 2, 3])
/-- Both threads cannot take the same 1. -/
#tooth simple2_atomicity : Forbidden (run (two' [xchg one 0, xchg one 0] [xchg 0 one]))

/-- `3_simple`: P0 exchanges 1 until it reads non-0; P1 exchanges 0 until it reads non-0. -/
litmus simple3 : Allowed (run (two' [xchg 0 one, xchg one one] [xchg one 0]) [ini, frm 0, frm 1] [0, 1, 2])
/-- One exchange by P0 does not satisfy two exchanges by P1. -/
#tooth simple3_atomicity : Forbidden (run (two' [xchg 0 one] [xchg one 0, xchg one 0]))

/-- `4_simple`: P0 loads until it reads non-0; P1 stores 1. -/
litmus simple4 : Allowed (run (two' [lda 0, lda one] [sta one]) [ini, frm 2, no] [2])
/-- Read-read coherence: P0 does not go back to 0. -/
#tooth simple4_corr : Forbidden (run (two' [lda one, lda 0] [sta one]))
/-- Without the store of P1 no run of P0 terminates: 1 has no source. -/
#tooth simple4_thinAir : Forbidden (run [(P 0 0, [lda one])])

/-- `5_simple`: `4_simple` with the threads exchanged. -/
litmus simple5 : Allowed (run (two' [sta one] [lda 0, lda one]) [no, ini, frm 0] [0])
#tooth simple5_corr : Forbidden (run (two' [sta one] [lda one, lda 0]))

/-- `6_simple`: P0 exchanges 1 and P1 loads, each until it reads non-0. -/
litmus simple6 : Allowed (run (two' [xchg 0 one, xchg one one] [lda one]) [ini, frm 0, frm 0] [0, 1])
/-- No thread writes 0, so only the first exchange reads 0. -/
#tooth simple6_atomicity : Forbidden (run (two' [xchg 0 one, xchg 0 one] [lda one]))

/-- `7_simple`: `6_simple` with the threads exchanged. -/
litmus simple7 : Allowed (run (two' [lda one] [xchg 0 one, xchg one one]) [frm 2, ini, frm 1] [1, 2])
#tooth simple7_atomicity : Forbidden (run (two' [lda one] [xchg 0 one, xchg 0 one]))

/-- `100_simple`: P0 exchanges 0 until it reads non-1; P1 stores 0, then exchanges 1 until non-0. -/
litmus simple100 : Allowed (run (two' [xchg 0 0] [sta 0, xchg 0 one, xchg one one])
  [ini, no, frm 1, frm 2] [0, 1, 2, 3])

/-- `101_simple`: P0 stores 1 and exchanges 1 until non-0; P1 exchanges 0 until non-0. -/
litmus simple101 : Allowed (run (two' [sta one, xchg one one] [xchg one 0]) [no, frm 0, frm 1] [0, 1, 2])
/-- Write-read coherence: P0 does not read 0 behind its own store of 1. -/
#tooth simple101_cowr : Forbidden (run (two' [sta one, xchg 0 one] [xchg 0 0]))

/-- `102_simple`: P0 exchanges 1 twice per round and leaves on reading 1 first or non-0 second; P1
exchanges 0 until it reads non-1. -/
litmus simple102 : Allowed (run (two' [xchg 0 one, xchg 0 one, xchg one one] [xchg one 0, xchg 0 0])
  [ini, frm 4, frm 1, frm 0, frm 3] [0, 3, 4, 1, 2])
/-- P1 has read 0, so it reset nothing between P0's two exchanges. -/
#tooth simple102_atomicity : Forbidden (run (two' [xchg 0 one, xchg 0 one] [xchg 0 0]))

/-- `103_simple`: P0 exchanges 1 and P1 exchanges 0, each until it reads non-0; P1 then stores 0. -/
litmus simple103 : Allowed (run (two' [xchg 0 one, xchg 0 one, xchg one one] [xchg one 0, sta 0])
  [ini, frm 4, frm 1, frm 0, no] [0, 3, 4, 1, 2])
/-- P1 alone never leaves its loop. -/
#tooth simple103_thinAir : Forbidden (run [(P 0 0, [xchg one 0])])

/-- `104_simple`: as `103_simple`, but P1 then exchanges 0 until it reads non-1. -/
litmus simple104 : Allowed (run
  (two' [xchg 0 one, xchg 0 one, xchg 0 one, xchg one one] [xchg one 0, xchg one 0, xchg 0 0])
  [ini, frm 4, frm 6, frm 2, frm 0, frm 1, frm 5] [0, 4, 1, 5, 6, 2, 3])
/-- P1 cannot read the same 1 in both of its loops. -/
#tooth simple104_atomicity : Forbidden (run (two' [xchg 0 one] [xchg one 0, xchg one 0]))

/-- `105_simple`: P0 exchanges 1 until non-0; P1 loads until non-0, then stores 0. -/
litmus simple105 : Allowed (run (two' [xchg 0 one, xchg one one] [lda one, sta 0])
  [ini, frm 0, frm 0, no] [0, 1, 3])
/-- While P1 still loads 0 it has not stored, so nothing resets the word for P0. -/
#tooth simple105_atomicity : Forbidden (run (two' [xchg 0 one, xchg 0 one] [lda 0]))

/-- `106_simple`: P0 exchanges 0 until it reads non-0; P1 stores 1 and exchanges 1 until non-0. -/
litmus simple106 : Allowed (run (two' [xchg one 0] [sta one, xchg 0 one, sta one, xchg one one])
  [frm 1, no, frm 0, no, frm 3] [1, 0, 2, 3, 4])
/-- P0 has read 0, so its exchange is before P1's store, and P1 reads its own store. -/
#tooth simple106_cowr : Forbidden (run (two' [xchg 0 0] [sta one, xchg 0 one]))

/-- `107_simple`: P0 stores 0 and exchanges 1 until it reads non-1; P1 exchanges 1 until non-0. -/
litmus simple107 : Allowed (run (two' [sta 0, xchg 0 one] [xchg 0 one, xchg one one])
  [no, frm 0, ini, frm 1] [2, 0, 1, 3])
/-- P0 alone never repeats its loop: an exchange does not read its own 1. -/
#tooth simple107_thinAir : Forbidden (run [(P 0 0, [sta 0, xchg one one])])

/-- `108_simple`: P0 exchanges 1 until it reads non-0; P1 exchanges 0 up to twice per round and leaves on
reading 1 first or non-0 second. -/
litmus simple108 : Allowed (run (two' [xchg 0 one, xchg one one] [xchg 0 0, xchg one 0])
  [frm 2, frm 0, ini, frm 1] [2, 0, 1, 3])
/-- P1 alone never reads 1. -/
#tooth simple108_thinAir : Forbidden (run [(P 0 0, [xchg 0 0, xchg one 0])])

end LeanSpv.Memory.Litmus
