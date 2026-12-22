import LeanSpv.Memory.Litmus.Notation

/-!
# Aliased descriptors and buffer device addresses

One `VkBuffer` reached through two references: a storage-buffer descriptor and a `PhysicalStorageBuffer`
pointer, or two storage-buffer bindings. Shader-domain availability and visibility are per reference, so
a barrier that makes a write visible through one reference leaves a read through the other racing. The
general statement is `Exec.aliased_read_races`.
-/

namespace LeanSpv.Memory.Litmus

open LeanSpv.Core

/-- The device address space is allocation 0. The buffer at address 256 is bound to storage-buffer
bindings 0 and 1, and binding 2 starts 4 bytes into it. -/
def oneBuffer : Layout := .ofList [
  ((.physicalStorageBuffer, 0), { alloc := 0 }),
  ((.storageBuffer, 0), { alloc := 0, base := 256 }),
  ((.storageBuffer, 1), { alloc := 0, base := 256 }),
  ((.storageBuffer, 2), { alloc := 0, base := 260 })]

/-- A word of storage-buffer binding `b`. -/
def ssbo (b addr : Nat) : Var := ⟨⟨.storageBuffer, b, addr⟩, 0⟩
/-- The word at a device address. -/
def bda (addr : Nat) : Var := ⟨⟨.physicalStorageBuffer, 0, addr⟩, 0⟩

/-- `barrier()` with every semantics bit that could help: acquire and release, storage-buffer memory,
availability and visibility. -/
def fullBarrier : Instr := cbar 0 .workgroup (acqRel ||| semsc0 ||| semav ||| semvis)

/-- Two threads of a workgroup: `x` is written, both execute the barrier, `y` is read. The accesses are
coherent at device scope. -/
def acrossBarrier (x y : Var) (v : UInt64) := [
  (P 0 0, [st .device x one (av := true), fullBarrier]),
  (P 1 0, [fullBarrier, ld .device y v (vis := true)])]

/-- Through one reference the barrier passes the message. -/
litmus unaliased_ssbo :
  Allowed (run (acrossBarrier (ssbo 0 0) (ssbo 0 0) one) [no, no, no, frm 0] [0] (layout := oneBuffer))
#tooth unaliased_ssbo_stale :
  Forbidden (run (acrossBarrier (ssbo 0 0) (ssbo 0 0) 0) (layout := oneBuffer))

/-- **Writing through a descriptor and reading the same bytes through a device address is a data race**,
in every consistent execution, across a full workgroup barrier. -/
#tooth aliased_ssbo_bda_without_device_domain_races :
  AlwaysRacy (run (acrossBarrier (ssbo 0 0) (bda 256) one) (layout := oneBuffer))
/-- Such executions exist. -/
#tooth aliased_ssbo_bda_racy :
  Racy (run (acrossBarrier (ssbo 0 0) (bda 256) one) [no, no, no, frm 0] [0] (layout := oneBuffer))
/-- The old value is reachable too. -/
#tooth aliased_ssbo_bda_stale :
  Racy (run (acrossBarrier (ssbo 0 0) (bda 256) 0) [no, no, no, ini] [0] (layout := oneBuffer))
/-- The same with two bindings of the buffer. -/
#tooth aliased_bindings_race :
  AlwaysRacy (run (acrossBarrier (ssbo 0 0) (ssbo 1 0) one) (layout := oneBuffer))
/-- Bindings at different offsets alias where they overlap: word 1 of binding 0 is word 0 of binding 2. -/
#tooth aliased_offset_race :
  AlwaysRacy (run (acrossBarrier (ssbo 0 4) (ssbo 2 0) one) (layout := oneBuffer))
litmus aliased_offset_disjoint :
  Allowed (run (acrossBarrier (ssbo 0 0) (ssbo 2 0) 0) [no, no, no, ini] [0] (layout := oneBuffer))
/-- With a buffer of its own behind each binding there is nothing to order. -/
litmus distinct_bindings :
  Allowed (run (acrossBarrier (ssbo 0 0) (ssbo 1 0) 0) [no, no, no, ini] [0])

/-- The reader after the writer, with a device-domain availability and visibility operation between them:
the `ssw` edges are those of a pipeline barrier between two dispatches. -/
def acrossDevice (x y : Var) (v : UInt64) :=
  acrossBarrier x y v ++ [(P 2 0, [avDevice, visDevice])]
/-- Writer, availability, visibility, reader. -/
def deviceEdges : List (Nat × Nat) := [(0, 4), (5, 3)]

/-- **Device-domain operations remove the race**, for the same accesses and barrier. -/
litmus aliased_ssbo_bda_device_domain :
  Allowed (run (acrossDevice (ssbo 0 0) (bda 256) one) [no, no, no, frm 0, no, no] [0]
    (ssw := deviceEdges) (layout := oneBuffer))
litmus aliased_ssbo_bda_device_domain_clean :
  NeverRacy (run (acrossDevice (ssbo 0 0) (bda 256) one) (ssw := deviceEdges) (layout := oneBuffer))
#tooth aliased_ssbo_bda_device_domain_stale :
  Forbidden (run (acrossDevice (ssbo 0 0) (bda 256) 0) (ssw := deviceEdges) (layout := oneBuffer))
/-- System synchronization without the device-domain operations does not. -/
#tooth aliased_ssbo_bda_ssw_only :
  AlwaysRacy (run (acrossBarrier (ssbo 0 0) (bda 256) one) (ssw := [(0, 3)]) (layout := oneBuffer))

/-- Atomics through two references are not mutually ordered. -/
#tooth aliased_descriptor_atomics : Racy (run [
  (P 0 0, [stAtom .device (ssbo 0 0) one]), (P 1 0, [stAtom .device (bda 256) two])]
  [no, no] [0, 1] (layout := oneBuffer))

/-! ## `Aliased` blocks in `Workgroup` storage

`VK_KHR_workgroup_memory_explicit_layout` gives them one common reference. -/

/-- A word of `shared` variable `b`. -/
def sharedVar (b addr : Nat) : Var := ⟨⟨.workgroup, b, addr⟩, 0⟩
/-- Two `shared` variables over one memory, with the common reference `ref`. -/
def sharedBlocks (ref : Option Nat) : Layout := .ofList [
  ((.workgroup, 0), { alloc := 0, ref := ref }), ((.workgroup, 1), { alloc := 0, ref := ref })]
def acrossShared (v : UInt64) := [
  (P 0 0, [st .workgroup (sharedVar 0 0) one (av := true), cbar 0 .workgroup (acqRel ||| semsc1)]),
  (P 1 0, [cbar 0 .workgroup (acqRel ||| semsc1), ld .workgroup (sharedVar 1 0) v (vis := true)])]

litmus shared_blocks :
  Allowed (run (acrossShared one) [no, no, no, frm 0] [0] (layout := sharedBlocks (some 0)))
#tooth shared_blocks_stale : Forbidden (run (acrossShared 0) (layout := sharedBlocks (some 0)))
/-- Variables without a common reference would race. -/
#tooth shared_variables : AlwaysRacy (run (acrossShared one) (layout := sharedBlocks none))

end LeanSpv.Memory.Litmus
