import LeanSpv.Memory.Litmus.Notation

/-!
# Dat3M control-barrier tests

`vendor/dat3m/litmus/barrier-*.litmus` and `quorum*.litmus`. The verdicts are those of the Dat3M
regression tables for Vulkan (assertions and races, with and without chains).

A quorum barrier `cbar 1, 1, q` releases once `q` threads have arrived. The threads that release
together execute one dynamic instance of the barrier, so a quorum test is a family of event structures,
one per grouping of the threads. A thread left out has an instance of its own.
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core

/-- `cbar.acq_rel.dv.semsc0`. -/
def cb (inst : Nat) : Instr := cbar inst .device (acqRel ||| semsc0)
/-- `st.av.dv.sc0 x, 1`. -/
def stX (x : Nat) : Instr := st .device (sc0 x) one (av := true)
/-- `ld.vis.dv.sc0 r, x` returning `v`. -/
def ldX (x : Nat) (v : UInt64) : Instr := ld .device (sc0 x) v (vis := true)

/-! ## `barrier-inscope`, `barrier-not-inscope` -/

/-- `barrier-inscope.litmus`, with P1 reading `v`. -/
def barrierInscope (v : UInt64) := [(P 0 0, [stX 0, cb 1]), (P 1 0, [cb 1, ldX 0 v])]

litmus barrier_inscope : Allowed (run (barrierInscope one) [no, no, no, frm 0] [0])
/-- `forall (P1:r0 == 1)`: the stale value is unreachable. -/
#tooth barrier_inscope_stale : Forbidden (run (barrierInscope 0))
litmus barrier_inscope_clean : NeverRacy (run (barrierInscope one))
litmus barrier_inscope_noChains :
  Allowed (run (barrierInscope one) [no, no, no, frm 0] [0] (chains := false))

/-- `barrier-not-inscope.litmus`: the threads are in different workgroups. -/
def barrierNotInscope (v : UInt64) := [(P 0 0, [stX 0, cb 1]), (P 0 1, [cb 1, ldX 0 v])]

/-- `forall (P1:r0 == 1)` fails: the stale value is reachable, through a race. -/
#tooth barrier_not_inscope : Racy (run (barrierNotInscope 0) [no, no, no, ini] [0])
#tooth barrier_not_inscope_racy : AlwaysRacy (run (barrierNotInscope one))

/-! ## `quorum1`: a write before the barrier, a read after it -/

/-- `quorum1-*.litmus` with barrier instances `a b c`. -/
def quorum1 (a b c : Nat) (v : UInt64) :=
  [(P 0 0, [stX 0, cb a]), (P 1 0, [cb b, ldX 0 v]), (P 2 0, [cb c])]

/-- `quorum1-fail.litmus`: all three threads release together, so `P1:r0 == 0` is unreachable. -/
#tooth quorum1_fail : Forbidden (run (quorum1 1 1 1 0))
litmus quorum1_fail_clean : Allowed (run (quorum1 1 1 1 one) [no, no, no, frm 0, no] [0])
/-- `quorum1-pass.litmus`: P1 and P2 release without P0, so `P1:r0 == 0` is reachable, with a race. -/
litmus quorum1_pass : Racy (run (quorum1 1 2 2 0) [no, no, no, ini, no] [0])

/-! ## `quorum2`: a read before the barrier, a write after it -/

/-- `quorum2-*.litmus`. -/
def quorum2 (a b c : Nat) (v : UInt64) :=
  [(P 0 0, [ldX 0 v, cb a]), (P 1 0, [cb b, stX 0]), (P 2 0, [cb c])]

/-- `quorum2-fail.litmus`: `P0:r0 == 1` would read from the future. -/
#tooth quorum2_fail : Forbidden (run (quorum2 1 1 1 one))
litmus quorum2_fail_clean : Allowed (run (quorum2 1 1 1 0) [ini, no, no, no, no] [3])
/-- `quorum2-pass.litmus`: P1 and P2 release first. -/
litmus quorum2_pass : Racy (run (quorum2 1 2 2 one) [frm 3, no, no, no, no] [3])

/-! ## `quorum3` -/

/-- `quorum3-fail.litmus`. -/
def quorum3f (a b c : Nat) :=
  [(P 0 0, [ldX 0 one, cb a]), (P 1 0, [cb b, stX 0, stX 4]), (P 2 0, [ldX 4 one, cb c])]

/-- P1 stores only after releasing with P0, with P2, or with both, and the thread it released with cannot
have seen the store: `P0:r0 == 1 /\ P2:r0 == 1` is unreachable in every grouping. -/
#tooth quorum3_fail_P0P1 : Forbidden (run (quorum3f 1 1 2))
#tooth quorum3_fail_P1P2 : Forbidden (run (quorum3f 2 1 1))
#tooth quorum3_fail_all : Forbidden (run (quorum3f 1 1 1))

/-- `quorum3-pass.litmus`. -/
def quorum3p (a b c : Nat) (v w : UInt64) :=
  [(P 0 0, [cb a, ldX 0 v]), (P 1 0, [stX 0, stX 4, cb b]), (P 2 0, [cb c, ldX 4 w])]

/-- P0 and P2 release without P1: both can read 0. -/
litmus quorum3_pass : Racy (run (quorum3p 1 2 1 0 0) [no, ini, no, no, no, no, ini] [2, 3])
/-- Releasing with all three threads excludes that outcome. -/
#tooth quorum3_all : Forbidden (run (quorum3p 1 1 1 0 0))

/-! ## `quorum4` -/

/-- `quorum4-fail.litmus`. -/
def quorum4f (a b c : Nat) :=
  [(P 0 0, [stX 0, cb a]), (P 1 0, [cb b, ldX 0 0, ldX 4 0]), (P 2 0, [stX 4, cb c])]

/-- P1 releases with P0, with P2, or with both, and so sees at least one store:
`P1:r0 == 0 /\ P1:r1 == 0` is unreachable. -/
#tooth quorum4_fail_P0P1 : Forbidden (run (quorum4f 1 1 2))
#tooth quorum4_fail_P1P2 : Forbidden (run (quorum4f 2 1 1))
#tooth quorum4_fail_all : Forbidden (run (quorum4f 1 1 1))

/-- `quorum4-pass.litmus`. -/
def quorum4p (a b c : Nat) :=
  [(P 0 0, [cb a, stX 0]), (P 1 0, [ldX 0 one, ldX 4 one, cb b]), (P 2 0, [cb c, stX 4])]

/-- P0 and P2 release first and store before P1 loads. -/
litmus quorum4_pass : Racy (run (quorum4p 1 2 1) [no, no, frm 1, frm 6, no, no, no] [1, 6])
/-- Releasing with all three threads excludes that outcome. -/
#tooth quorum4_all : Forbidden (run (quorum4p 1 1 1))

end LeanSpv.Memory.Litmus
