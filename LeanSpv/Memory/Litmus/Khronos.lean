import LeanSpv.Memory.Litmus.Notation

/-!
# Tests of the Khronos model

Tests named after `alloy/tests/*.test` of the Khronos Vulkan-MemoryModel repository, the regression suite
of `spirv.als` (CC-BY 4.0). `SATISFIABLE consistent && #dr=0` is `Allowed`, and `NOSOLUTION consistent`
is `Forbidden`. Where a test leaves a load's value open, the stale value is checked as well.

The abstract classes `SC0` and `SC1` are storage-buffer and image memory here, since `Workgroup` memory is
not shared between workgroups. `SLOC x y` puts both on one allocation (`slocL`).
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core

/-- `sc1`: a word covered by `ImageMemory` semantics. -/
def scI (addr : Nat) : Var := ⟨⟨.image, 0, addr⟩, 0⟩
/-- `SLOC`: storage-buffer and image words with equal addresses are the same memory. -/
def slocL : Layout := .ofList [((.storageBuffer, 0), { alloc := 0 }), ((.image, 0), { alloc := 0 })]
/-- `semsc1`. -/
def semI : MemSemMask := .imageMemory

/-! ## Message passing through atomics -/

/-- `mp`: plain payload with per-instruction availability and visibility, release/acquire flag. -/
def mp (v : UInt64) := [
  (P 0 0, [st .device (sc0 0) one (av := true), stAtom .workgroup (sc0 4) one (rel ||| semsc0)]),
  (P 1 0, [ldAtom .workgroup (sc0 4) one (acq ||| semsc0), ld .device (sc0 0) v (vis := true)])]

litmus khr_mp : Allowed (run (mp one) [no, no, frm 1, frm 0] [0, 1])
#tooth khr_mp_stale : Forbidden (run (mp 0))

/-- `noncohmp`: the availability and visibility come from the semantics of the atomics. -/
def noncohmp (v : UInt64) := [
  (P 0 0, [st .workgroup (sc0 0) one, stAtom .workgroup (sc0 4) one (rel ||| semav ||| semsc0)]),
  (P 1 0, [ldAtom .workgroup (sc0 4) one (acq ||| semvis ||| semsc0), ld .workgroup (sc0 0) v])]

litmus khr_noncohmp : Allowed (run (noncohmp one) [no, no, frm 1, frm 0] [0, 1])
#tooth khr_noncohmp_stale : Forbidden (run (noncohmp 0))

/-- `noncohmpfail`: availability of `y` does not make `x` available. -/
#tooth khr_noncohmpfail : AlwaysRacy (run [
  (P 0 0, [st .workgroup (sc0 0) one, st .device (sc0 4) one (av := true),
    stAtom .workgroup (sc0 8) one (rel ||| semsc0)]),
  (P 1 0, [ldAtom .workgroup (sc0 8) one (acq ||| semsc0), ld .device (sc0 0) one (vis := true)])])

/-- `noncohmpfail2`: the release names the wrong storage class. -/
#tooth khr_noncohmpfail2 : AlwaysRacy (run [
  (P 0 0, [st .workgroup (sc0 0) one, stAtom .workgroup (sc0 8) one (rel ||| semav ||| semI)]),
  (P 1 0, [ldAtom .workgroup (sc0 8) one (acq ||| semvis ||| semsc0), ld .workgroup (sc0 0) one])])

/-- `privmp`: private accesses cannot pass messages. -/
#tooth khr_privmp : AlwaysRacy (run [
  (P 0 0, [st .workgroup (sc0 0) one (priv := true), stAtom .workgroup (sc0 4) one (rel ||| semav ||| semsc0)]),
  (P 1 0, [ldAtom .workgroup (sc0 4) one (acq ||| semvis ||| semsc0),
    ld .workgroup (sc0 0) one (priv := true)])])

/-! ## Fences -/

/-- `fencefence`: release fence, relaxed flag, acquire fence, with flag scope `s` and reader workgroup
`g`. -/
def fencefence (s : Scope) (g : Nat) (v : UInt64) := [
  (P 0 0, [st .device (sc0 0) one (av := true), membar .workgroup (rel ||| semsc0),
    stAtom s (sc0 4) one]),
  (P 1 g, [ldAtom s (sc0 4) one, membar .workgroup (acq ||| semsc0),
    ld .device (sc0 0) v (vis := true)])]

litmus khr_fencefence : Allowed (run (fencefence .workgroup 0 one) [no, no, no, frm 2, no, frm 0] [0, 2])
#tooth khr_fencefence_stale : Forbidden (run (fencefence .workgroup 0 0))
/-- `fencefencebroken`: workgroup-scope fences do not synchronize two workgroups, even through a
device-scope flag. -/
#tooth khr_fencefencebroken : AlwaysRacy (run (fencefence .device 1 one))

/-- `noncohmpbar`: availability and visibility by device-scope fences. -/
litmus khr_noncohmpbar : Allowed (run [
  (P 0 0, [st .device (sc0 0) one, membar .device (rel ||| semav ||| semsc0), stAtom .device (sc0 4) one]),
  (P 0 1, [ldAtom .device (sc0 4) one, membar .device (acq ||| semvis ||| semsc0), ld .device (sc0 0) one])]
  [no, no, no, frm 2, no, frm 0] [0, 2])

/-- `scnottransitive`: two fences in a row with different scopes and storage classes do not order the store
against the synchronization of the second. -/
#tooth khr_scnottransitive : AlwaysRacy (run [
  (P 0 0, [st .device (sc0 0) one (av := true), membar .workgroup (rel ||| semsc0 ||| semI),
    membar .device (rel ||| semI), stAtom .device (scI 0) one]),
  (P 0 1, [ldAtom .device (scI 0) one, membar .device (acq ||| semI),
    membar .workgroup (acq ||| semsc0 ||| semI), ld .device (sc0 0) one (vis := true)])])

/-! ## Scopes -/

/-- `mpinscope1`: device-scope message passing between workgroups. -/
#tooth khr_mpinscope1 : Forbidden (run [
  (P 0 0, [stAtom .device (sc0 0) one (rel ||| semsc0), stAtom .device (sc0 4) one (rel ||| semsc0)]),
  (P 0 1, [ldAtom .device (sc0 4) one (acq ||| semsc0), ldAtom .device (sc0 0) 0 (acq ||| semsc0)])])

/-- `mpnotinscope1`: the workgroup-scope payload atomics are out of each other's scope, but the
device-scope availability chain orders them. -/
#tooth khr_mpnotinscope1 : Forbidden (run [
  (P 0 0, [stAtom .workgroup (sc0 0) one (rel ||| semsc0), stAtom .device (sc0 4) one (rel ||| semav ||| semsc0)]),
  (P 0 1, [ldAtom .device (sc0 4) one (acq ||| semvis ||| semsc0),
    ldAtom .workgroup (sc0 0) 0 (acq ||| semsc0)])])

/-- `mpnotinscope2`: without the availability chain the same payload races. -/
#tooth khr_mpnotinscope2 : Racy (run [
  (P 0 0, [stAtom .workgroup (sc0 0) one (rel ||| semsc0), stAtom .device (sc0 4) one (rel ||| semsc0)]),
  (P 0 1, [ldAtom .device (sc0 4) one (acq ||| semsc0), ldAtom .workgroup (sc0 0) 0 (acq ||| semsc0)])]
  [no, no, frm 1, ini] [0, 1])

/-- `qfmp`, with the reader in queue family `q`. -/
def qfmp (q : Nat) (v : UInt64) := [
  (P 0 0, [st .queueFamily (sc0 0) one (av := true), stAtom .queueFamily (sc0 4) one (rel ||| semsc0)]),
  (P 0 1 (qf := q), [ldAtom .queueFamily (sc0 4) one (acq ||| semsc0),
    ld .queueFamily (sc0 0) v (vis := true)])]

litmus khr_qfmp : Allowed (run (qfmp 0 one) [no, no, frm 1, frm 0] [0, 1])
#tooth khr_qfmp_stale : Forbidden (run (qfmp 0 0))
/-- `qfmpfail`: queue-family scope does not reach another queue family. -/
#tooth khr_qfmpfail : AlwaysRacy (run (qfmp 1 one))

/-! ## Availability and visibility chains -/

/-- `scopeaccum`: a workgroup barrier followed by a device barrier. The execution scope of the second
is the device. -/
def scopeaccum (v : UInt64) := [
  (P 0 0, [st .device (sc0 0) one (av := true), cbar 1 .workgroup (acqRel ||| semsc0)]),
  (P 1 0, [cbar 1 .workgroup (acqRel ||| semsc0), cbar 2 .device (acqRel ||| semsc0) (exec := .device)]),
  (P 0 1, [cbar 2 .device (acqRel ||| semsc0) (exec := .device), ld .device (sc0 0) v (vis := true)])]

litmus khr_scopeaccum : Allowed (run (scopeaccum one) [no, no, no, no, no, frm 0] [0])
#tooth khr_scopeaccum_stale : Forbidden (run (scopeaccum 0))

/-- `mp3transitive`: thread 0 makes `x` available to its workgroup, and thread 1 to the device. -/
def mp3transitive (chains : Bool) (rf : List (List (Option Nat))) (co : List Nat) := run [
  (P 0 0, [st .workgroup (sc0 0) one (av := true), stAtom .workgroup (scI 4) one (rel ||| semsc0 ||| semI)]),
  (P 1 0, [ldAtom .workgroup (scI 4) one (acq ||| semsc0 ||| semI),
    stAtom .device (scI 8) one (rel ||| semsc0 ||| semI ||| semav)]),
  (P 0 1, [ldAtom .device (scI 8) one (acq ||| semsc0 ||| semI), ld .device (sc0 0) one (vis := true)])]
  rf co (chains := chains)

litmus khr_mp3transitive : Allowed (mp3transitive true [no, no, frm 1, no, frm 3, frm 0] [0, 1, 3])
/-- `NOCHAINS`: on a device without availability and visibility chains the same program races. -/
#tooth khr_mp3transitive_noChains :
  Racy (mp3transitive false [no, no, frm 1, no, frm 3, frm 0] [0, 1, 3])

/-! ## Coherence -/

/-- `corr`: two readers cannot disagree on the order of two stores. -/
#tooth khr_corr : Forbidden (run [
  (P 0 0, [ldAtom .device (sc0 0) two, ldAtom .device (sc0 0) one]),
  (P 0 1, [ldAtom .device (sc0 0) one, ldAtom .device (sc0 0) two]),
  (P 0 2, [stAtom .device (sc0 0) two]), (P 0 3, [stAtom .device (sc0 0) one])])

/-- `coww`: a reader sees the stores of one thread in program order. -/
#tooth khr_coww : Forbidden (run [
  (P 0 0, [stAtom .device (sc0 0) one, stAtom .device (sc0 0) two]),
  (P 0 1, [ldAtom .device (sc0 0) two, ldAtom .device (sc0 0) one])])

/-- `cowr`: a thread does not read a value older than its own store. -/
#tooth khr_cowr : Forbidden (run [
  (P 0 0, [stAtom .device (sc0 0) one, ldAtom .device (sc0 0) two]), (P 0 1, [stAtom .device (sc0 0) two]),
  (P 0 2, [ldAtom .device (sc0 0) two, ldAtom .device (sc0 0) one])])

/-- `corw`: a thread does not read a value newer than its later store. -/
#tooth khr_corw : Forbidden (run [
  (P 0 0, [ldAtom .device (sc0 0) two, stAtom .device (sc0 0) one]), (P 0 1, [stAtom .device (sc0 0) two]),
  (P 0 2, [ldAtom .device (sc0 0) one, ldAtom .device (sc0 0) two])])

/-! ## Read-modify-write after a barrier -/

/-- `noncohrmw`: a plain store, a barrier, then one exchange in each thread. -/
def noncohrmw (r₀ w₀ r₁ w₁ : UInt64) := [
  (P 0 0, [st .workgroup (sc0 0) one (av := true), cbar 0 .workgroup (acqRel ||| semsc0),
    rmw .workgroup (sc0 0) r₀ w₀]),
  (P 1 0, [cbar 0 .workgroup (acqRel ||| semsc0), rmw .workgroup (sc0 0) r₁ w₁])]

litmus khr_noncohrmw : Allowed (run (noncohrmw two three one two) [no, no, frm 4, no, frm 0] [0, 4, 2])
/-- `noncohrmwfail`: both exchanges cannot take the plain store. -/
#tooth khr_noncohrmwfail : Forbidden (run (noncohrmw one two one two))

/-! ## Release sequences -/

/-- `releaseseq1`: a relaxed store after the release, then a read-modify-write of the store. -/
def releaseseq1 := [
  (P 0 0, [stAtom .workgroup (sc0 0) one (rel ||| semsc0), stAtom .workgroup (sc0 0) two]),
  (P 1 0, [rmw .workgroup (sc0 0) two three])]

litmus khr_releaseseq1 : Allowed (run releaseseq1 [no, no, frm 1] [0, 1, 2])

/-- `NOSOLUTION consistent[X] && (#rs>1)`: the store of the same thread does not continue the release
sequence, which is the release alone. -/
theorem khr_releaseseq1_rs (rf : List (List (Option Nat))) (co : List Nat)
    (hc : VulkanConsistent ((run releaseseq1).withWitness rf co)) :
    ((run releaseseq1).withWitness rf co).bitRs.length ≤ 1 := by
  have := (run releaseseq1).checkAll_sound
    (φ := fun e => !checkConsistent e || Nat.ble e.bitRs.length 1) (by decide +kernel) rf co hc
  rw [(checkConsistent_iff _).2 hc] at this
  exact Nat.le_of_ble_eq_true (by simpa using this)

/-- `releaseseq2`: a read-modify-write of the release itself. -/
def releaseseq2 := run [
  (P 0 0, [stAtom .workgroup (sc0 0) one (rel ||| semsc0), stAtom .workgroup (sc0 0) three]),
  (P 1 0, [rmw .workgroup (sc0 0) one two])] [no, no, frm 0] [0, 2, 1]

litmus khr_releaseseq2 : Allowed releaseseq2

/-- `SATISFIABLE consistent[X] && (#rs=2)`: the release and the read-modify-write. -/
theorem khr_releaseseq2_rs : VulkanConsistent releaseseq2 ∧ releaseseq2.bitRs = [(0, 0), (0, 2)] :=
  ⟨khr_releaseseq2.1, by decide +kernel⟩

/-! ## System synchronization -/

/-- `ssw1`: private accesses of the same memory through different references and storage classes, ordered
by device-domain operations issued on the host. -/
def ssw1 (v : UInt64) := [
  (P 0 0, [st .device (sc0 0) one (priv := true)]), (P 1 0, [avDevice, visDevice]),
  (P 2 0, [ld .device (scI 0) v (priv := true)])]
/-- `SSW 0 1`, `SSW 1 2`. -/
def ssw1Edges : List (Nat × Nat) := [(0, 1), (0, 2), (1, 3), (2, 3)]

litmus khr_ssw1 : Allowed (run (ssw1 one) [no, no, no, frm 0] [0] (ssw := ssw1Edges) (layout := slocL))
#tooth khr_ssw1_stale : Forbidden (run (ssw1 0) (ssw := ssw1Edges) (layout := slocL))

/-- `ssw2`: system synchronization without availability and visibility is not enough. -/
#tooth khr_ssw2 : AlwaysRacy (run [
  (P 0 0, [st .device (sc0 0) one (priv := true)]), (P 1 0, [ld .device (sc0 0) one (priv := true)])]
  (ssw := [(0, 1)]))

/-- `ssw4`: nor are the operations of the shader domain, when the references differ. -/
#tooth khr_ssw4 : AlwaysRacy (run [
  (P 0 0, [st .device (sc0 0) one (av := true)]), (P 1 0, [ld .device (scI 0) one (vis := true)])]
  (ssw := [(0, 1)]) (layout := slocL))

/-! ## Storage classes that share memory -/

/-- `atomwrongsc`: an atomic load of `x` and a later plain store of its alias `z` in the other class. The
atomics name only `semsc0`, which suffices because the load is itself an acquire with `semsc0`. -/
def atomwrongsc := [
  (P 0 0, [ldAtom .workgroup (scI 0) 0 (acq ||| semsc0), stAtom .workgroup (sc0 4) one (rel ||| semsc0)]),
  (P 1 0, [ldAtom .workgroup (sc0 4) one (acq ||| semsc0), st .device (sc0 0) one (av := true)])]

litmus khr_atomwrongsc : Allowed (run atomwrongsc [ini, no, frm 1, no] [1, 3] (layout := slocL))
litmus khr_atomwrongsc_clean : NeverRacy (run atomwrongsc (layout := slocL))

/-- `test11`: a load, a barrier, and a store of the alias in the other class. Write-after-read needs no
availability, so it does not need a common reference. -/
def test11 := [
  (P 0 0, [ld .device (sc0 0) 0 (vis := true), cbar 0 .workgroup (acqRel ||| semsc0 ||| semI)]),
  (P 1 0, [cbar 0 .workgroup (acqRel ||| semsc0 ||| semI), st .device (scI 0) one (av := true)])]

litmus khr_test11 : Allowed (run test11 [ini, no, no, no] [3] (layout := slocL))
litmus khr_test11_clean : NeverRacy (run test11 (layout := slocL))

#leanspv_verify_axioms khr_releaseseq1_rs
#leanspv_verify_axioms khr_releaseseq2_rs

end LeanSpv.Memory.Litmus
