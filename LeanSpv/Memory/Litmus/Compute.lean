import LeanSpv.Memory.Litmus.Notation

/-!
# Compute-shader scenarios

Each pattern a compute kernel relies on, next to the smallest change that breaks it.
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core

/-! ## `barrier()` and shared memory

Two invocations of a workgroup in different subgroups: one writes a `shared` word, both execute one
`OpControlBarrier(Workgroup, m, s)`, the other reads. -/

/-- The accesses are `coherent`: they carry `MakePointerAvailable` and `MakePointerVisible`. -/
def sharedMp (m : Scope) (s : MemSemMask) (v : UInt64) := [
  (P 0 0, [st .workgroup (sc1 0) one (av := true), cbar 0 m s]),
  (P 1 0, [cbar 0 m s, ld .workgroup (sc1 0) v (vis := true)])]

/-- `Workgroup, Workgroup, AcquireRelease | WorkgroupMemory` passes the message. -/
litmus shared_barrier :
  Allowed (run (sharedMp .workgroup (acqRel ||| semsc1) one) [no, no, no, frm 0] [0])
#tooth shared_barrier_stale : Forbidden (run (sharedMp .workgroup (acqRel ||| semsc1) 0))
litmus shared_barrier_clean : NeverRacy (run (sharedMp .workgroup (acqRel ||| semsc1) one))

/-- A barrier without memory semantics synchronizes execution only. -/
#tooth shared_barrier_noSemantics :
  Racy (run (sharedMp .workgroup .none 0) [no, no, no, ini] [0])
#tooth shared_barrier_noSemantics_racy : AlwaysRacy (run (sharedMp .workgroup .none one))
/-- `AcquireRelease` without any storage-class bit is not a legal operand (`ACQ+REL = SEMSC0+SEMSC1`), and
the accesses race. -/
#tooth shared_barrier_noClass_illFormed : IllFormed (run (sharedMp .workgroup acqRel one))
#tooth shared_barrier_wrongClass : AlwaysRacy (run (sharedMp .workgroup (acqRel ||| semsc0) one))

/-- The same without availability and visibility operations on the accesses. -/
def sharedMpNoncoherent (s : MemSemMask) (v : UInt64) := [
  (P 0 0, [st .workgroup (sc1 0) one, cbar 0 .workgroup s]),
  (P 1 0, [cbar 0 .workgroup s, ld .workgroup (sc1 0) v])]

/-- Under the Vulkan memory model `AcquireRelease | WorkgroupMemory` alone orders the accesses but does
not make the write available: this is a data race. -/
#tooth shared_barrier_unavailable : AlwaysRacy (run (sharedMpNoncoherent (acqRel ||| semsc1) one))
/-- `MakeAvailable | MakeVisible` on the barrier repairs it. -/
litmus shared_barrier_avvis : Allowed
  (run (sharedMpNoncoherent (acqRel ||| semsc1 ||| semav ||| semvis) one) [no, no, no, frm 0] [0])
#tooth shared_barrier_avvis_stale :
  Forbidden (run (sharedMpNoncoherent (acqRel ||| semsc1 ||| semav ||| semvis) 0))
/-- Availability without visibility is not enough for the reader. -/
#tooth shared_barrier_avOnly : AlwaysRacy (run (sharedMpNoncoherent (acqRel ||| semsc1 ||| semav) one))

/-! ## Memory scope -/

/-- A subgroup-scope barrier does not synchronize two subgroups. -/
#tooth subgroup_scope_barrier : AlwaysRacy (run (sharedMp .subgroup (acqRel ||| semsc1) one))

/-- Release-acquire at memory scope `m` between subgroup 0 and subgroup `g`. -/
def flagMp (m : Scope) (g : Nat) (r a : MemSemMask) (v : UInt64) := [
  (P 0 0 (lane := 0), [st .workgroup (sc0 0) one (av := true), stAtom m (sc0 4) one r]),
  (P g 0 (lane := 1), [ldAtom m (sc0 4) one a, ld .workgroup (sc0 0) v (vis := true)])]

litmus subgroup_scope_flag : Allowed (run (flagMp .subgroup 0 (rel ||| semsc0) (acq ||| semsc0) one)
  [no, no, frm 1, frm 0] [0, 1])
#tooth subgroup_scope_flag_mismatch :
  AlwaysRacy (run (flagMp .subgroup 1 (rel ||| semsc0) (acq ||| semsc0) one))

/-! ## Storage class -/

/-- A storage-buffer write before a barrier with storage classes `s`. -/
def ssboMp (s : MemSemMask) (v : UInt64) := [
  (P 0 0, [st .workgroup (sc0 0) one (av := true), cbar 0 .workgroup (acqRel ||| s)]),
  (P 1 0, [cbar 0 .workgroup (acqRel ||| s), ld .workgroup (sc0 0) v (vis := true)])]

litmus ssbo_uniformMemory : Allowed (run (ssboMp semsc0 one) [no, no, no, frm 0] [0])
/-- `WorkgroupMemory` does not cover storage buffers. -/
#tooth ssbo_workgroupMemory : AlwaysRacy (run (ssboMp semsc1 one))
#tooth ssbo_workgroupMemory_stale : Racy (run (ssboMp semsc1 0) [no, no, no, ini] [0])

/-! ## Release and acquire -/

litmus relAcq : Allowed (run (flagMp .workgroup 1 (rel ||| semsc0) (acq ||| semsc0) one)
  [no, no, frm 1, frm 0] [0, 1])
#tooth relAcq_stale : Forbidden (run (flagMp .workgroup 1 (rel ||| semsc0) (acq ||| semsc0) 0))
/-- Relaxed atomics do not synchronize. -/
#tooth relaxed_racy : AlwaysRacy (run (flagMp .workgroup 1 .none .none one))
#tooth acquire_only_racy : AlwaysRacy (run (flagMp .workgroup 1 .none (acq ||| semsc0) one))

/-- The acquire reads from a read-modify-write that continues the release sequence. -/
def relSeq (v : UInt64) := [
  (P 0 0, [st .workgroup (sc0 0) one (av := true), stAtom .workgroup (sc0 4) one (rel ||| semsc0)]),
  (P 1 0, [rmw .workgroup (sc0 4) one two]),
  (P 2 0, [ldAtom .workgroup (sc0 4) two (acq ||| semsc0), ld .workgroup (sc0 0) v (vis := true)])]

litmus release_sequence : Allowed (run (relSeq one) [no, no, frm 1, frm 2, frm 0] [0, 1, 2])
#tooth release_sequence_stale : Forbidden (run (relSeq 0))

/-! ## Availability to the device -/

/-- Message passing to another workgroup in queue family `q`, with the payload made available at scope
`s`. -/
def deviceMp (s : Scope) (q : Nat) (v : UInt64) := [
  (P 0 0, [st s (sc0 0) one (av := true), stAtom .device (sc0 4) one (rel ||| semsc0)]),
  (P 0 1 (qf := q), [ldAtom .device (sc0 4) one (acq ||| semsc0), ld .device (sc0 0) v (vis := true)])]

litmus device_availability : Allowed (run (deviceMp .device 1 one) [no, no, frm 1, frm 0] [0, 1])
/-- Available to the workgroup is not available to the shader domain. -/
#tooth workgroup_availability : AlwaysRacy (run (deviceMp .workgroup 0 one))
/-- Available to the queue family is enough inside it, and not outside. -/
litmus queueFamily_availability :
  Allowed (run (deviceMp .queueFamily 0 one) [no, no, frm 1, frm 0] [0, 1])
#tooth queueFamily_availability_mismatch : AlwaysRacy (run (deviceMp .queueFamily 1 one))

/-! ## `atomicAdd` -/

/-- Two concurrent `atomicAdd(counter, 1)` returning `a` and `b`. -/
def add2 (a b : UInt64) := [
  (P 0 0, [rmw .workgroup (sc0 0) a (a + 1)]), (P 1 0, [rmw .workgroup (sc0 0) b (b + 1)])]

litmus atomicAdd_01 : Allowed (run (add2 0 1) [ini, frm 0] [0, 1])
litmus atomicAdd_10 : Allowed (run (add2 1 0) [frm 1, ini] [1, 0])
/-- The lost update: both threads get ticket 0. -/
#tooth atomicAdd_00 : Forbidden (run (add2 0 0))
#tooth atomicAdd_11 : Forbidden (run (add2 1 1))

/-! ## Polling a word that others update

A search kernel lets every workgroup lower one word with `atomicMin`, and reads it now and then to see whether to go on. If the
read is a plain load, it races with the updates of the other workgroups. Two shaders of dsig-vulkan do this. -/

/-- One workgroup updates a word, another reads it with `read`. -/
def poll (read : Instr) := [(P 0 0, [rmw .device (sc0 0) 0 one]), (P 0 1, [read])]

#tooth poll_plain : AlwaysRacy (run (poll (ld .workgroup (sc0 0) 0)))
#tooth poll_plain_new : AlwaysRacy (run (poll (ld .workgroup (sc0 0) one)))
/-- `coherent` makes the read visible, but does not order it with the update. -/
#tooth poll_coherent : AlwaysRacy (run (poll (ld .queueFamily (sc0 0) 0 (vis := true))))
#tooth poll_coherent_new : AlwaysRacy (run (poll (ld .queueFamily (sc0 0) one (vis := true))))
/-- Such executions exist. -/
#tooth poll_coherent_racy : Racy (run (poll (ld .queueFamily (sc0 0) 0 (vis := true))) [ini, ini] [0])
/-- An atomic read without any semantics is enough. -/
litmus poll_atomic : NeverRacy (run (poll (ldAtom .device (sc0 0) 0)))
litmus poll_atomic_new : NeverRacy (run (poll (ldAtom .device (sc0 0) one)))
litmus poll_atomic_allowed : Allowed (run (poll (ldAtom .device (sc0 0) one)) [ini, frm 0] [0])

/-! ## Footprints -/

/-- A byte-wide plain access. -/
def st8 (addr : Nat) (v : UInt64) : Instr :=
  ⟨.write (sc0 addr).loc 1 v false, .workgroup, semav, false, 0⟩

/-- Two threads write neighbouring bytes, and after a barrier a third loads the 32-bit word: the bytes
come from different writes. -/
def bytes := [
  (P 0 0, [st8 0 1, cbar 0 .workgroup (acqRel ||| semsc0)]),
  (P 1 0, [st8 1 2, cbar 0 .workgroup (acqRel ||| semsc0)]),
  (P 2 0, [cbar 0 .workgroup (acqRel ||| semsc0), ld .workgroup (sc0 0) 0x0201 (vis := true)])]

litmus mixed_size_read :
  Allowed (run bytes [no, no, no, no, no, [some 0, some 2, none, none]] [0, 2])

/-- Overlapping atomics of different widths are not mutually ordered. -/
#tooth mixed_size_atomics : Racy (run [
  (P 0 0, [stAtom .workgroup (sc0 0) one]),
  (P 1 0, [⟨.write (sc0 0).loc 1 2 true, .workgroup, .none, false, 0⟩])] [no, no] [0, 1])
/-- Nor are atomics through different references. -/
#tooth aliased_atomics : Racy (run [
  (P 0 0, [stAtom .workgroup (sc0 0) one]),
  (P 1 0, [{ stAtom .workgroup (sc0 0) two with ref := 1 }])] [no, no] [0, 1])
litmus same_reference_atomics : Allowed (run [
  (P 0 0, [stAtom .workgroup (sc0 0) one]), (P 1 0, [stAtom .workgroup (sc0 0) two])] [no, no] [0, 1])

/-- `shared` memory is separate in every workgroup; a storage buffer is not. -/
litmus shared_per_workgroup : Allowed (run [
  (P 0 0, [st .workgroup (sc1 0) one]), (P 0 1, [st .workgroup (sc1 0) two])] [no, no] [0, 1])
#tooth ssbo_across_workgroups : Racy (run [
  (P 0 0, [st .workgroup (sc0 0) one]), (P 0 1, [st .workgroup (sc0 0) two])] [no, no] [0, 1])

end LeanSpv.Memory.Litmus
