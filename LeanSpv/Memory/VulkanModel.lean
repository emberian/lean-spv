import LeanSpv.Core.Types
import LeanSpv.Memory.Relations

/-!
# The Vulkan + SPIR-V memory consistency model (`LeanSpv.Memory.VulkanModel`)

A port of the Khronos Alloy specification `vendor/khronos/spirv.als` (CC-BY 4.0), cross-checked against
the Dat3M formulation `vendor/dat3m/vulkan-common.cat` (MIT). Names follow `spirv.als`.

Where this file generalizes `spirv.als`:

* **Storage classes.** `spirv.als` has two abstract classes `SC0`, `SC1`; here there is one per SPIR-V
  storage-class semantics bit (`SemClass`), and `ithb` ranges over every non-empty set of them.
* **Bytes.** `spirv.als` assumes `sloc` is an equivalence. Accesses here are byte ranges, and overlap is
  not transitive, so `rf`, `fr` and the consistency axioms are stated per byte (`Cell`). When all
  overlapping accesses have the same footprint this is the event-level axiom of `spirv.als`
  (`coherence_iff_eventLevel` in `LeanSpv.Memory.DrfTheorems`).
* **Per-instance storage.** `Workgroup` variables are a different memory in every workgroup, and
  invocation-private variables a different memory in every invocation (`Cell.home`).
* **Values.** Events carry values, and every byte read agrees with its source or with initial memory.
* **`co`.** As in Dat3M, `asmo` is the restriction of a coherence order to mutually-ordered atomics.
-/

namespace LeanSpv.Memory

open LeanSpv.Core

/-! ## Storage-class semantics -/

/-- The storage-class bits of `MemorySemantics` (`SC0`, `SC1` of `spirv.als`, one per SPIR-V class). -/
inductive SemClass where
  | uniform | subgroup | workgroup | crossWorkgroup | atomicCounter | image | output
  deriving DecidableEq, Repr, Inhabited

namespace SemClass

def all : List SemClass :=
  [.uniform, .subgroup, .workgroup, .crossWorkgroup, .atomicCounter, .image, .output]

theorem mem_all (c : SemClass) : c ∈ all := by cases c <;> decide

def flag : SemClass → MemSemMask
  | .uniform        => .uniformMemory
  | .subgroup       => .subgroupMemory
  | .workgroup      => .workgroupMemory
  | .crossWorkgroup => .crossWorkgroupMemory
  | .atomicCounter  => .atomicCounterMemory
  | .image          => .imageMemory
  | .output         => .outputMemory

/-- The semantics class that covers accesses to a storage class. -/
def ofStorage? : StorageClass → Option SemClass
  | .workgroup => some .workgroup
  | .storageBuffer | .physicalStorageBuffer | .uniform => some .uniform
  | .crossWorkgroup => some .crossWorkgroup
  | .atomicCounter => some .atomicCounter
  | .image => some .image
  | .output => some .output
  | _ => none

theorem covers_iff (m : MemSemMask) (sc : StorageClass) :
    m.coversStorageClass sc = true ↔ ∃ c, ofStorage? sc = some c ∧ m.has c.flag = true := by
  cases sc <;> simp [MemSemMask.coversStorageClass, ofStorage?, flag]

end SemClass

/-! ## Byte cells -/

/-- One byte of memory. `home` separates the instances of `Workgroup` and invocation-private storage. -/
structure Cell where
  home : ThreadId
  loc  : MemLoc
  deriving DecidableEq, Repr, Inhabited

/-- The thread coordinates that identify an instance of storage class `sc` for thread `t`. -/
def homeOf (sc : StorageClass) (t : ThreadId) : ThreadId :=
  if sc.isInvocationPrivate then t
  else if sc = .workgroup then ⟨t.queueFamily, t.workgroup, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

/-- Byte `k` of a value, little-endian. -/
def byteOf (v : UInt64) (k : Nat) : Nat := (v.toNat >>> (8 * k)) % 256

end LeanSpv.Memory

/-! ## Event classification -/

namespace LeanSpv.Core.MemEvent

open LeanSpv.Memory

variable (e : MemEvent)

/-- Event class `R`. -/
def isR : Bool := match e.kind with | .read .. | .rmw .. => true | _ => false
/-- Event class `W`. -/
def isW : Bool := match e.kind with | .write .. | .rmw .. => true | _ => false
/-- `R + W`. -/
def isAccess : Bool := e.isR || e.isW
/-- Event class `A`. -/
def isA : Bool := match e.kind with | .read _ _ _ a | .write _ _ _ a => a | .rmw .. => true | _ => false
/-- Event class `CBAR`. -/
def isCBAR : Bool := match e.kind with | .controlBarrier .. => true | _ => false
def isBarrier : Bool := match e.kind with | .controlBarrier .. | .memoryBarrier => true | _ => false
/-- Event class `F`: a memory barrier, or a control barrier that has memory semantics. -/
def isF : Bool := e.isBarrier && (e.memSem.hasAcq || e.memSem.hasRel)
/-- Event class `ACQ`. -/
def isACQ : Bool := e.memSem.hasAcq && ((e.isR && e.isA) || e.isF)
/-- Event class `REL`. -/
def isREL : Bool := e.memSem.hasRel && ((e.isW && e.isA) || e.isF)
def isSync : Bool := e.isACQ || e.isREL
/-- Event class `SEMAV`. -/
def isSEMAV : Bool := e.isREL && e.memSem.hasAv
/-- Event class `SEMVIS`. -/
def isSEMVIS : Bool := e.isACQ && e.memSem.hasVis
/-- Event class `AV`: atomic writes, and writes with `MakePointerAvailable`. -/
def isAV : Bool := e.isW && (e.isA || e.memSem.hasAv)
/-- Event class `VIS`: atomic reads, and reads with `MakePointerVisible`. -/
def isVIS : Bool := e.isR && (e.isA || e.memSem.hasVis)
def isAVDEVICE : Bool := match e.kind with | .deviceAvail => true | _ => false
def isVISDEVICE : Bool := match e.kind with | .deviceVis => true | _ => false

def loc : MemLoc := match e.kind with
  | .read l .. | .write l .. | .rmw l .. => l
  | _ => default

/-- Footprint width in bytes; `0` for events that are not accesses. -/
def width : Nat := match e.kind with
  | .read _ w .. | .write _ w .. | .rmw _ w .. => w
  | _ => 0

def readVal : UInt64 := match e.kind with | .read _ _ v _ | .rmw _ _ v _ => v | _ => 0
def writtenVal : UInt64 := match e.kind with | .write _ _ v _ | .rmw _ _ _ v => v | _ => 0

/-- Event class `NONPRIV`. Atomics are always non-private. -/
def isNONPRIV : Bool :=
  e.isAccess && (e.isA || (!e.isPriv && !e.loc.storageClass.isInvocationPrivate))

def semClass? : Option SemClass := SemClass.ofStorage? e.loc.storageClass

/-- Number of bytes whose source `rf` must give. -/
def readWidth : Nat := if e.isR then e.width else 0

/-- Byte `k` of the footprint. -/
def cell (k : Nat) : Cell :=
  ⟨homeOf e.loc.storageClass e.thread, { e.loc with byteAddr := e.loc.byteAddr + k }⟩

/-- The footprint contains the byte `c`. -/
def touches (c : Cell) : Bool :=
  e.isAccess && c.loc.storageClass == e.loc.storageClass && c.loc.binding == e.loc.binding
    && c.home == homeOf e.loc.storageClass e.thread
    && Nat.ble e.loc.byteAddr c.loc.byteAddr && Nat.blt c.loc.byteAddr (e.loc.byteAddr + e.width)

/-- Offset of `c` in the footprint. -/
def offset (c : Cell) : Nat := c.loc.byteAddr - e.loc.byteAddr

def readByte (c : Cell) : Nat := byteOf e.readVal (e.offset c)
def writtenByte (c : Cell) : Nat := byteOf e.writtenVal (e.offset c)

/-- Both events access the same storage instance and their byte ranges intersect. -/
def overlaps (f : MemEvent) : Bool :=
  e.isAccess && f.isAccess && e.loc.storageClass == f.loc.storageClass && e.loc.binding == f.loc.binding
    && homeOf e.loc.storageClass e.thread == homeOf f.loc.storageClass f.thread
    && Nat.blt e.loc.byteAddr (f.loc.byteAddr + f.width)
    && Nat.blt f.loc.byteAddr (e.loc.byteAddr + e.width)
    && Nat.blt 0 e.width && Nat.blt 0 f.width

/-- Both events access exactly the same bytes. -/
def sameFootprint (f : MemEvent) : Bool :=
  e.overlaps f && e.loc.byteAddr == f.loc.byteAddr && e.width == f.width

end LeanSpv.Core.MemEvent

namespace LeanSpv.Memory

open LeanSpv.Core

/-! ## Candidate executions -/

/-- `i` occurs strictly before `j` in the list. -/
def before : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | x :: xs, i, j => (Nat.beq x i && xs.elem j) || before xs i j

/-- A candidate execution (`sig Exec`). The static part is `events`, `init`, `refs`, `ssw`, `chains`;
the witness chosen at run time is `rf` and `co`. -/
structure Exec where
  events : Array MemEvent
  /-- `rf[r][k]`: the write that byte `k` of read `r` takes its value from; `none` is initial memory. -/
  rf     : List (List (Option Nat))
  /-- All writes, in coherence order. Only its restriction to overlapping writes is meaningful. -/
  co     : List Nat
  /-- Initial memory. -/
  init   : Cell → UInt8 := fun _ => 0
  /-- `pgmsref`: the reference (variable or descriptor) each access goes through. -/
  refs   : List Nat := []
  /-- System-synchronizes-with (queue submission, semaphores, fences). -/
  ssw    : List (Nat × Nat) := []
  /-- `vulkanMemoryModelAvailabilityVisibilityChains`. -/
  chains : Bool := true

namespace Exec

variable (ex : Exec)

def size : Nat := ex.events.size
def ev (i : Nat) : MemEvent := ex.events.getD i default

/-- The events whose index satisfies `p`. -/
def isel (p : Nat → Bool) : ESet := fun i => i < ex.size ∧ p i = true

/-- The pairs of events whose indices satisfy `p`. -/
def prel (p : Nat → Nat → Bool) : Rel := fun i j => i < ex.size ∧ j < ex.size ∧ p i j = true

/-! ### Sets -/

abbrev W : ESet := ex.isel fun i => (ex.ev i).isW
abbrev R : ESet := ex.isel fun i => (ex.ev i).isR
abbrev RW : ESet := ex.isel fun i => (ex.ev i).isAccess
abbrev F : ESet := ex.isel fun i => (ex.ev i).isF
abbrev A : ESet := ex.isel fun i => (ex.ev i).isA
abbrev ACQ : ESet := ex.isel fun i => (ex.ev i).isACQ
abbrev REL : ESet := ex.isel fun i => (ex.ev i).isREL
abbrev CBAR : ESet := ex.isel fun i => (ex.ev i).isCBAR
abbrev AV : ESet := ex.isel fun i => (ex.ev i).isAV
abbrev VIS : ESet := ex.isel fun i => (ex.ev i).isVIS
abbrev SEMAV : ESet := ex.isel fun i => (ex.ev i).isSEMAV
abbrev SEMVIS : ESet := ex.isel fun i => (ex.ev i).isSEMVIS
abbrev AVDEVICE : ESet := ex.isel fun i => (ex.ev i).isAVDEVICE
abbrev VISDEVICE : ESet := ex.isel fun i => (ex.ev i).isVISDEVICE
abbrev NONPRIV : ESet := ex.isel fun i => (ex.ev i).isNONPRIV
abbrev PRIV : ESet := ex.RW \ ex.NONPRIV

/-- Events with memory scope `s` (`SCOPESG`, `SCOPEWG`, `SCOPEQF`, `SCOPEDEV`). -/
abbrev SCOPE (s : Scope) : ESet := ex.isel fun i => (ex.ev i).memScope == s

/-- Accesses to storage in one of the classes `M`. -/
abbrev SC (M : List SemClass) : ESet := ex.isel fun i =>
  (ex.ev i).isAccess && M.any fun c => (ex.ev i).semClass? == some c

/-- Acquire/release events whose semantics include all of the classes `M`. -/
abbrev SEMSC (M : List SemClass) : ESet := ex.isel fun i =>
  (ex.ev i).isSync && M.all fun c => (ex.ev i).memSem.has c.flag

/-- Scope at least queue family. -/
abbrev SCOPEge_QF : ESet := ex.SCOPE .device ∪ ex.SCOPE .queueFamily
/-- Scope at least workgroup. -/
abbrev SCOPEge_WG : ESet := ex.SCOPEge_QF ∪ ex.SCOPE .workgroup
/-- Scope at least subgroup. -/
abbrev SCOPEge_SG : ESet := ex.SCOPEge_WG ∪ ex.SCOPE .subgroup

abbrev AVSHADER : ESet := (ex.AV ∪ ex.SEMAV) ∩ ex.SCOPE .device
abbrev VISSHADER : ESet := (ex.VIS ∪ ex.SEMVIS) ∩ ex.SCOPE .device
abbrev AVQF : ESet := (ex.AV ∪ ex.SEMAV) ∩ ex.SCOPEge_QF
abbrev VISQF : ESet := (ex.VIS ∪ ex.SEMVIS) ∩ ex.SCOPEge_QF
abbrev AVWG : ESet := (ex.AV ∪ ex.SEMAV) ∩ ex.SCOPEge_WG
abbrev VISWG : ESet := (ex.VIS ∪ ex.SEMVIS) ∩ ex.SCOPEge_WG
/-- The intersection with the scopes is Dat3M's; `spirv.als` gets it from "every scope is one of four". -/
abbrev AVSG : ESet := (ex.AV ∪ ex.SEMAV) ∩ ex.SCOPEge_SG
abbrev VISSG : ESet := (ex.VIS ∪ ex.SEMVIS) ∩ ex.SCOPEge_SG

/-! ### Static relations -/

/-- Same thread. -/
abbrev sthd : Rel := ex.prel fun i j => (ex.ev i).thread == (ex.ev j).thread

/-- Threads in the same instance of a scope (`ThreadId.inSameScope`). -/
def sameInstance (s : Scope) (a b : ThreadId) : Bool := match s with
  | .invocation  => a == b
  | .subgroup    => a.queueFamily == b.queueFamily && a.workgroup == b.workgroup && a.subgroup == b.subgroup
  | .workgroup   => a.queueFamily == b.queueFamily && a.workgroup == b.workgroup
  | .queueFamily => a.queueFamily == b.queueFamily
  | .device      => true
  | .crossDevice => true

theorem sameInstance_iff (s : Scope) (a b : ThreadId) :
    sameInstance s a b = true ↔ a.inSameScope b s := by
  cases s <;> simp [sameInstance, ThreadId.inSameScope, and_assoc]

abbrev sameScope (s : Scope) : Rel := ex.prel fun i j => sameInstance s (ex.ev i).thread (ex.ev j).thread
/-- Same subgroup. -/
abbrev ssg : Rel := ex.sameScope .subgroup
/-- Same workgroup. -/
abbrev swg : Rel := ex.sameScope .workgroup
/-- Same queue family. -/
abbrev sqf : Rel := ex.sameScope .queueFamily

/-- Program order. -/
abbrev po : Rel := ex.prel fun i j =>
  (ex.ev i).thread == (ex.ev j).thread && Nat.blt (ex.ev i).poIndex (ex.ev j).poIndex

/-- Same location: the byte footprints overlap. -/
abbrev sloc : Rel := ex.prel fun i j => (ex.ev i).overlaps (ex.ev j)

/-- The same bytes exactly. -/
abbrev sameBytes : Rel := ex.prel fun i j => (ex.ev i).sameFootprint (ex.ev j)

/-- Same reference, on accesses. -/
abbrev sref : Rel := ex.prel fun i j =>
  (ex.ev i).isAccess && (ex.ev j).isAccess && Nat.beq (ex.refs.getD i 0) (ex.refs.getD j 0)

/-- The dynamic instance and execution scope of a control barrier. -/
def cbarKey (e : MemEvent) : Option (Nat × Scope) := match e.kind with
  | .controlBarrier d s => some (d, s)
  | _ => none

/-- Same dynamic instance of `OpControlBarrier`: equal instance number and execution scope, executed by
threads of the same instance of that execution scope. -/
def sameBarrier (e f : MemEvent) : Bool := match cbarKey e, cbarKey f with
  | some (d, s), some (d', s') => Nat.beq d d' && s == s' && sameInstance s e.thread f.thread
  | _, _ => false

abbrev scbarinst : Rel := ex.prel fun i j => sameBarrier (ex.ev i) (ex.ev j)

/-- System-synchronizes-with. -/
abbrev sysSync : Rel := ex.prel fun i j => ex.ssw.any fun p => Nat.beq p.1 i && Nat.beq p.2 j

/-- `(SC0 -> SEMSC0) + (SC1 -> SEMSC1)`: from an access to an acquire/release event whose semantics
cover the storage class of the access (`scToSem_iff`). -/
abbrev scToSem : Rel := ex.prel fun i j =>
  (ex.ev i).isAccess && (ex.ev j).isSync
    && (ex.ev j).memSem.coversStorageClass (ex.ev i).loc.storageClass

/-- Events in each other's memory-scope instance. -/
def inscope : Rel :=
  (ex.SCOPE .device ×ˢ ex.SCOPE .device)
    ∪ (ex.sqf ∩ (ex.SCOPEge_QF ×ˢ ex.SCOPEge_QF))
    ∪ (ex.swg ∩ (ex.SCOPEge_WG ×ˢ ex.SCOPEge_WG))
    ∪ (ex.ssg ∩ (ex.SCOPEge_SG ×ˢ ex.SCOPEge_SG))

/-- Mutually-ordered atomics: the same set of bytes, the same reference, in each other's scope. -/
def mutordatom : Rel :=
  (ex.sameBytes ∩ ex.sref ∩ (ex.A ×ˢ ex.A) ∩ ex.inscope) \ Rel.id

/-- The accesses an availability or visibility operation may include. -/
def avvisinc : Rel :=
  (ex.RW ×ˢ ex.AVDEVICE) ∪ (ex.VISDEVICE ×ˢ ex.RW)
    ∪ (ex.scToSem ∩ (ex.RW ×ˢ ex.SEMAV))
    ∪ (ex.scToSem ⁻¹ʳ ∩ (ex.SEMVIS ×ˢ ex.RW))
    ∪ Rel.rai (⟦ex.AV ∪ ex.VIS⟧ ⨾ (ex.sref ∩ ex.sloc))

/-- An access before a barrier or atomic whose semantics cover it. -/
def posctosem : Rel := ex.po ∩ ex.scToSem
/-- An access after a barrier or atomic whose semantics cover it. -/
def posemtosc : Rel := ex.po ∩ ex.scToSem ⁻¹ʳ

/-! ### Dynamic relations -/

/-- The source of byte `k` of read `r`. -/
def src (r k : Nat) : Option Nat := (ex.rf.getD r []).getD k none

/-- The events that access byte `c`. -/
abbrev touch (c : Cell) : ESet := ex.isel fun i => (ex.ev i).touches c

/-- `r` reads byte `c` from `w`. -/
abbrev rfAt (c : Cell) : Rel := ex.prel fun w r =>
  (ex.ev r).isR && (ex.ev r).touches c && ex.src r ((ex.ev r).offset c) == some w

/-- `r` reads byte `c` from initial memory. -/
abbrev initAt (c : Cell) : ESet := ex.isel fun r =>
  (ex.ev r).isR && (ex.ev r).touches c && ex.src r ((ex.ev r).offset c) == none

/-- `r` reads at least one byte from `w`. -/
abbrev rf' : Rel := ex.prel fun w r =>
  (ex.ev r).isR && (List.range (ex.ev r).width).any fun k => ex.src r k == some w

/-- `RFINIT`: reads that take at least one byte from initial memory. -/
abbrev RFINIT : ESet := ex.isel fun r =>
  (ex.ev r).isR && (List.range (ex.ev r).width).any fun k => ex.src r k == none

/-- Coherence order on overlapping writes. -/
abbrev co' : Rel := ex.sloc ∩ ex.prel fun i j => before ex.co i j

/-- Scoped modification order: coherence order on mutually-ordered atomic writes. -/
def asmo : Rel := ex.co' ∩ ex.mutordatom

/-- Release sequence. -/
def rs : Rel := ⟦ex.REL ∩ ex.A⟧ ⨾ Rel.star (Rel.imm ex.asmo ⨾ ⟦ex.R ∩ ex.W⟧)
/-- Hypothetical release sequence, whose release is an earlier fence. -/
def hypors : Rel := ⟦ex.W ∩ ex.A⟧ ⨾ Rel.star (Rel.imm ex.asmo ⨾ ⟦ex.R ∩ ex.W⟧)

/-- `rf` between mutually-ordered atomics. -/
def rfAtom : Rel := ex.rf' ∩ ex.mutordatom

/-- Release to acquire through control barriers of one dynamic instance. -/
def swBarrier : Rel :=
  ⟦ex.REL ∩ ex.F⟧ ⨾ Rel.rc ex.po ⨾ ⟦ex.CBAR⟧ ⨾ ((ex.scbarinst ∩ ex.inscope) \ Rel.id)
    ⨾ ⟦ex.CBAR⟧ ⨾ Rel.rc ex.po ⨾ ⟦ex.ACQ ∩ ex.F⟧

/-- Synchronizes-with. -/
def sw : Rel := ex.inscope ∩
  ( (⟦ex.REL ∩ ex.A⟧ ⨾ ex.rs ⨾ ex.rfAtom ⨾ ⟦ex.ACQ ∩ ex.A⟧)
  ∪ (⟦ex.REL ∩ ex.F⟧ ⨾ ex.posemtosc ⨾ ⟦ex.A ∩ ex.W⟧ ⨾ ex.hypors ⨾ ex.rfAtom ⨾ ⟦ex.ACQ ∩ ex.A⟧)
  ∪ (⟦ex.REL ∩ ex.A⟧ ⨾ ex.rs ⨾ ex.rfAtom ⨾ ⟦ex.A ∩ ex.R⟧ ⨾ ex.posctosem ⨾ ⟦ex.ACQ ∩ ex.F⟧)
  ∪ (⟦ex.REL ∩ ex.F⟧ ⨾ ex.posemtosc ⨾ ⟦ex.A ∩ ex.W⟧ ⨾ ex.hypors ⨾ ex.rfAtom ⨾ ⟦ex.A ∩ ex.R⟧
      ⨾ ex.posctosem ⨾ ⟦ex.ACQ ∩ ex.F⟧)
  ∪ ex.swBarrier )

/-- One step of `ithb` for the storage classes `M`. -/
def ithbStep (M : List SemClass) : Rel :=
  ex.sysSync
    ∪ (⟦ex.SEMSC M⟧ ⨾ ex.sw ⨾ ⟦ex.SEMSC M⟧)
    ∪ (⟦ex.SC M ∪ ex.SEMSC M⟧ ⨾ ex.po ⨾ ⟦ex.REL ∩ ex.SEMSC M⟧)
    ∪ (⟦ex.ACQ ∩ ex.SEMSC M⟧ ⨾ ex.po ⨾ ⟦ex.SC M ∪ ex.SEMSC M⟧)

/-- Inter-thread-happens-before for the storage classes `M`. -/
def ithb (M : List SemClass) : Rel := (ex.ithbStep M) ⁺ʳ

/-- Inter-thread-happens-before for some non-empty set of storage classes. -/
def ithbAny : Rel := fun i j => ∃ M, M ≠ [] ∧ ex.ithb M i j

/-- Happens-before. -/
def hb : Rel := ex.ithbAny ∪ ex.po

/-- `chains & r`: without the chains feature only trivial chains count. -/
def chained (r : Rel) : Rel := if ex.chains then r else r ∩ Rel.id

/-! Availability chains, up to each memory domain. -/

def avsg : Rel := ⟦ex.AVSG⟧
def avToWg : Rel := Rel.rc (ex.avsg ⨾ (ex.hb ∩ ex.ssg ∩ ex.avvisinc))
def avwg : Rel := ex.chained ex.avToWg ⨾ ⟦ex.AVWG⟧
def avToQf : Rel := ex.avToWg ⨾ Rel.rc (ex.avwg ⨾ (ex.hb ∩ ex.swg ∩ ex.avvisinc))
def avqf : Rel := ex.chained ex.avToQf ⨾ ⟦ex.AVQF⟧
def avToSh : Rel := ex.avToQf ⨾ Rel.rc (ex.avqf ⨾ (ex.hb ∩ ex.sqf ∩ ex.avvisinc))
def avsh : Rel := ex.chained ex.avToSh ⨾ ⟦ex.AVSHADER⟧

/-! Visibility chains, down from each memory domain. -/

def vissg : Rel := ⟦ex.VISSG⟧
def visFromWg : Rel := Rel.rc ((ex.hb ∩ ex.ssg ∩ ex.avvisinc) ⨾ ex.vissg)
def viswg : Rel := ⟦ex.VISWG⟧ ⨾ ex.chained ex.visFromWg
def visFromQf : Rel := Rel.rc ((ex.hb ∩ ex.swg ∩ ex.avvisinc) ⨾ ex.viswg) ⨾ ex.visFromWg
def visqf : Rel := ⟦ex.VISQF⟧ ⨾ ex.chained ex.visFromQf
def visFromSh : Rel := Rel.rc ((ex.hb ∩ ex.sqf ∩ ex.avvisinc) ⨾ ex.visqf) ⨾ ex.visFromQf
def vissh : Rel := ⟦ex.VISSHADER⟧ ⨾ ex.chained ex.visFromSh

/-- An access and an availability/visibility operation of its own thread that includes it. -/
def selfInc : Rel := Rel.rc ex.po ∩ ex.avvisinc

/-- Write-after-write through a memory domain: `av` makes the write available, `ord` orders. -/
def waw (av ord : Rel) : Rel :=
  (⟦ex.W ∩ ex.NONPRIV⟧ ⨾ ex.selfInc ⨾ av ⨾ ord) ⨾ ⟦ex.W ∩ ex.NONPRIV⟧
/-- Read-after-write through a memory domain, with the visibility operation `vis`. -/
def raw (av ord vis : Rel) : Rel :=
  (⟦ex.W ∩ ex.NONPRIV⟧ ⨾ ex.selfInc ⨾ av ⨾ ord) ⨾ vis ⨾ ex.selfInc ⨾ ⟦ex.R ∩ ex.NONPRIV⟧

/-- Location-ordered. -/
def locord : Rel := ex.sloc ∩
  ( (ex.hb ∩ ex.sthd ∩ ex.sref)
  ∪ (⟦ex.R ∩ ex.NONPRIV⟧ ⨾ ex.hb ⨾ ⟦ex.RW ∩ ex.NONPRIV⟧)
  ∪ (⟦ex.R⟧ ⨾ ex.sysSync ⁺ʳ ⨾ ⟦ex.RW⟧)
  ∪ (ex.sref ∩
      ( ex.waw ex.avsg (ex.hb ∩ ex.ssg) ∪ ex.raw ex.avsg (ex.hb ∩ ex.ssg) ex.vissg
      ∪ ex.waw ex.avwg (ex.hb ∩ ex.swg) ∪ ex.raw ex.avwg (ex.hb ∩ ex.swg) ex.viswg
      ∪ ex.waw ex.avqf (ex.hb ∩ ex.sqf) ∪ ex.raw ex.avqf (ex.hb ∩ ex.sqf) ex.visqf
      ∪ ex.waw ex.avsh ex.hb ∪ ex.raw ex.avsh ex.hb ex.vissh ))
  ∪ (⟦ex.W⟧ ⨾ (ex.hb ∩ ex.avvisinc) ⨾ ⟦ex.AVDEVICE⟧ ⨾ ex.hb ⨾ ⟦ex.W⟧)
  ∪ (⟦ex.W⟧ ⨾ (ex.hb ∩ ex.avvisinc) ⨾ ⟦ex.AVDEVICE⟧ ⨾ ex.hb ⨾ ⟦ex.VISDEVICE⟧
      ⨾ (ex.hb ∩ ex.avvisinc) ⨾ ⟦ex.R⟧) )

/-- A relation restricted to the accesses of byte `c`. -/
def at_ (r : Rel) (c : Cell) : Rel := r ∩ (ex.touch c ×ˢ ex.touch c)

/-- From-read at byte `c`: the read took a value older than the write. -/
def frAt (c : Cell) : Rel :=
  ( ((ex.rfAt c) ⁻¹ʳ ⨾ ((ex.W ×ˢ ex.W) ∩ ex.at_ ex.locord c))
  ∪ ((ex.rfAt c) ⁻¹ʳ ⨾ ex.at_ ex.asmo c)
  ∪ (ex.initAt c ×ˢ (ex.W ∩ ex.touch c)) ) \ Rel.id

/-- Data race (`dr`): conflicting accesses to a common byte that are neither mutually-ordered atomics nor
location-ordered. -/
def dr : Rel := ex.sloc ∩
  (((((ex.W ×ˢ ex.W) ∪ (ex.W ×ˢ ex.R) ∪ (ex.R ×ˢ ex.W)) \ ex.mutordatom) \ Rel.id) \ Rel.rai ex.locord)

/-- Visible-to: location-ordered write to read with no write between. -/
def visto : Rel := Rel.imm (⟦ex.W⟧ ⨾ ex.locord) ⨾ ⟦ex.R⟧

end Exec

/-! ## Well-formedness -/

/-- Every raw semantics bit is on an instruction that may carry it. -/
def semanticsOk (e : MemEvent) : Bool :=
  let m := e.memSem
  -- `ACQ in ((R&A)+F)`, `REL in ((W&A)+F)`, `F in (ACQ+REL)`
  (!m.hasAcq || (e.isR && e.isA) || e.isBarrier) && (!m.hasRel || (e.isW && e.isA) || e.isBarrier)
    && (!(match e.kind with | .memoryBarrier => true | _ => false) || m.hasAcq || m.hasRel)
    -- `AV in W`, `VIS in R`, `SEMAV in REL`, `SEMVIS in ACQ`
    && (!m.hasAv || e.isREL || (e.isW && !e.isA)) && (!m.hasVis || e.isACQ || (e.isR && !e.isA))
    -- `ACQ+REL = SEMSC0+SEMSC1`
    && (e.isSync == SemClass.all.any fun c => m.has c.flag)
    -- `A+F+CBAR in SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV`
    && (!(e.isA || e.isBarrier) || e.memScope == .subgroup || e.memScope == .workgroup
        || e.memScope == .queueFamily || e.memScope == .device)

/-- The access has a width SPIR-V supports, its values fit it, and shared storage has a semantics class
(`SC0+SC1 = R+W`). -/
def accessOk (e : MemEvent) : Bool :=
  !e.isAccess || ((e.width == 1 || e.width == 2 || e.width == 4 || e.width == 8)
    && Nat.blt e.readVal.toNat (2 ^ (8 * e.width)) && Nat.blt e.writtenVal.toNat (2 ^ (8 * e.width))
    && (!e.isNONPRIV || e.semClass?.isSome || e.loc.storageClass.isInvocationPrivate))

namespace Exec

variable (ex : Exec)

/-- `s` is a legal source for byte `k` of read `r`: another write to that byte with that byte value, or
initial memory with that byte value. -/
def srcOk (r k : Nat) : Option Nat → Bool
  | none => (ex.init ((ex.ev r).cell k)).toNat == byteOf (ex.ev r).readVal k
  | some w => Nat.blt w ex.size && !Nat.beq w r && (ex.ev w).isW && (ex.ev w).touches ((ex.ev r).cell k)
      && (ex.ev w).writtenByte ((ex.ev r).cell k) == byteOf (ex.ev r).readVal k

/-- The well-formedness facts of `sig Exec`, beyond those that hold by construction. -/
structure WellFormed : Prop where
  /-- Events are listed by identifier. -/
  eids : ∀ i, i < ex.size → (ex.ev i).eid = i
  /-- `(sthd - iden) = rai[po]`: program order is total on each thread. -/
  poTotal : Rel.Empty ((ex.sthd \ Rel.id) \ Rel.rai ex.po)
  semantics : ∀ i, i < ex.size → semanticsOk (ex.ev i) = true
  accesses : ∀ i, i < ex.size → accessOk (ex.ev i) = true
  /-- `no scbarinst & rai[po]` -/
  barrierOncePerThread : Rel.Empty (ex.scbarinst ∩ Rel.rai ex.po)
  /-- `no (po.scbarinst.po & scbarinst)` -/
  barrierOrder : Rel.Empty ((ex.po ⨾ ex.scbarinst ⨾ ex.po) ∩ ex.scbarinst)
  /-- All participants of a control barrier instance have the same memory scope. -/
  barrierScope : ∀ s ∈ [Scope.device, .queueFamily, .workgroup, .subgroup],
    Rel.Empty (ex.scbarinst ⨾ ⟦ex.SCOPE s⟧ \ (ex.SCOPE s ×ˢ ex.SCOPE s))
  barrierAcq : Rel.Empty (ex.scbarinst ⨾ ⟦ex.ACQ⟧ \ (ex.ACQ ×ˢ ex.ACQ))
  barrierRel : Rel.Empty (ex.scbarinst ⨾ ⟦ex.REL⟧ \ (ex.REL ×ˢ ex.REL))
  barrierSem : ∀ c ∈ SemClass.all,
    Rel.Empty (ex.scbarinst ⨾ ⟦ex.SEMSC [c]⟧ \ (ex.SEMSC [c] ×ˢ ex.SEMSC [c]))
  /-- `rf` has one entry per event and one source per byte read. -/
  rfSize : ex.rf.length = ex.size
  rfRow : ∀ r, r < ex.size → (ex.rf.getD r []).length = (ex.ev r).readWidth
  /-- Every byte read has a source at the same location with the same value. -/
  rfSource : ∀ r, r < ex.size → ∀ k, k < (ex.ev r).readWidth → ex.srcOk r k (ex.src r k) = true
  /-- `co` lists every write exactly once, so it is a strict total order on them. -/
  coNodup : ex.co.Nodup
  coWrites : ∀ w ∈ ex.co, ex.W w
  coTotal : ∀ w, w < ex.size → (ex.ev w).isW = true → w ∈ ex.co
  /-- `strict_partial_order[asmo]` -/
  asmoTrans : Rel.Empty ((ex.asmo ⨾ ex.asmo) \ ex.asmo)

/-! ## Consistency and race freedom -/

/-- `pred consistent`, with the well-formedness facts of `sig Exec`. The names `VulkanConsistent` and
`VulkanRaceFree` are the public entry points. -/
structure _root_.LeanSpv.Memory.VulkanConsistent : Prop where
  wf : ex.WellFormed
  /-- `is_acyclic[locord + rf + fr + asmo]`, at every byte. -/
  coherence : ∀ c, Rel.Acyclic
    (ex.at_ ex.locord c ∪ ex.rfAt c ∪ ex.frAt c ∪ ex.at_ ex.asmo c)
  /-- `no (rf . stor[R-A]) & twoplus[stor[W] . locord]`: a non-atomic read does not read a shadowed
  write. -/
  noShadow : ∀ c, Rel.Empty
    ((ex.rfAt c ⨾ ⟦ex.R \ ex.A⟧) ∩ Rel.twoplus (⟦ex.W⟧ ⨾ ex.at_ ex.locord c))
  /-- An atomic read that takes one byte from an atomic write with the same footprint takes all of them
  from it. In `spirv.als` this holds because `rf` relates whole accesses. -/
  singleCopy : ∀ r, ex.R r → ex.A r → ∀ k, k < (ex.ev r).width → ∀ w, ex.src r k = some w →
    (ex.ev w).isA = true → (ex.ev w).sameFootprint (ex.ev r) = true →
    ∀ k', k' < (ex.ev r).width → ex.src r k' = some w

end Exec

/-- `pred racefree`: no data race. -/
def VulkanRaceFree (ex : Exec) : Prop := Rel.Empty ex.dr

/-- Some conflicting pair of accesses races. -/
def HasDataRace (ex : Exec) : Prop := ∃ i j, ex.dr i j

theorem raceFree_iff_not_hasDataRace (ex : Exec) : VulkanRaceFree ex ↔ ¬ HasDataRace ex :=
  ⟨fun h ⟨i, j, hij⟩ => h i j hij, fun h i j hij => h ⟨i, j, hij⟩⟩

/-! ## Basic facts -/

namespace Exec

variable {ex : Exec}

theorem scToSem_iff {i j : Nat} : ex.scToSem i j ↔ ∃ c, ex.SC [c] i ∧ ex.SEMSC [c] j := by
  simp only [scToSem, prel, isel, SC, SEMSC, Bool.and_eq_true, SemClass.covers_iff, MemEvent.semClass?,
    List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.or_false, Bool.and_true, beq_iff_eq]
  constructor
  · rintro ⟨hi, hj, ⟨ha, hs⟩, c, hc, hf⟩; exact ⟨c, ⟨hi, ha, hc⟩, hj, hs, hf⟩
  · rintro ⟨c, ⟨hi, ha, hc⟩, hj, hs, hf⟩; exact ⟨hi, hj, ⟨ha, hs⟩, c, hc, hf⟩

theorem touches_iff {e : MemEvent} {c : Cell} : e.touches c = true ↔
    e.isAccess = true ∧ c.loc.storageClass = e.loc.storageClass ∧ c.loc.binding = e.loc.binding ∧
      c.home = homeOf e.loc.storageClass e.thread ∧ e.loc.byteAddr ≤ c.loc.byteAddr ∧
      c.loc.byteAddr < e.loc.byteAddr + e.width := by
  simp [MemEvent.touches, Nat.blt, and_assoc, Nat.succ_le_iff]

theorem overlaps_iff {e f : MemEvent} :
    e.overlaps f = true ↔ ∃ c, e.touches c = true ∧ f.touches c = true := by
  simp only [touches_iff]
  simp only [MemEvent.overlaps, Bool.and_eq_true, beq_iff_eq, Nat.blt, Nat.ble_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨⟨homeOf e.loc.storageClass e.thread, ⟨e.loc.storageClass, e.loc.binding,
      max e.loc.byteAddr f.loc.byteAddr⟩⟩, ⟨h1, rfl, rfl, rfl, ?_, ?_⟩, ⟨h2, h3, h4, h5, ?_, ?_⟩⟩ <;>
      simp only <;> omega
  · rintro ⟨c, ⟨h1, h2, h3, h4, h5, h6⟩, ⟨g1, g2, g3, g4, g5, g6⟩⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, g1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← h2, g2]
    · rw [← h3, g3]
    · rw [← h4, g4]
    all_goals omega

theorem sloc_iff {i j : Nat} : ex.sloc i j ↔ ∃ c, ex.touch c i ∧ ex.touch c j := by
  simp only [sloc, prel, touch, isel, overlaps_iff]
  constructor
  · rintro ⟨hi, hj, c, h1, h2⟩; exact ⟨c, ⟨hi, h1⟩, hj, h2⟩
  · rintro ⟨c, ⟨hi, h1⟩, hj, h2⟩; exact ⟨hi, hj, c, h1, h2⟩

theorem sloc_symm {i j : Nat} (h : ex.sloc i j) : ex.sloc j i := by
  rw [sloc_iff] at *; obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h2, h1⟩

theorem mem_before {l : List Nat} {i j : Nat} (h : before l i j = true) : i ∈ l ∧ j ∈ l := by
  induction l with
  | nil => simp [before] at h
  | cons x xs ih =>
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem,
      decide_eq_true_eq] at h
    rcases h with ⟨rfl, h⟩ | h
    · exact ⟨.head _, .tail _ h⟩
    · exact ⟨.tail _ (ih h).1, .tail _ (ih h).2⟩

theorem before_irrefl {l : List Nat} (hl : l.Nodup) (i : Nat) : before l i i = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [Bool.eq_false_iff]
    intro h
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem,
      decide_eq_true_eq] at h
    rcases h with ⟨rfl, h⟩ | h
    · exact hl.1 h
    · rw [ih hl.2] at h; cases h

theorem before_total {l : List Nat} {i j : Nat} (hi : i ∈ l) (hj : j ∈ l) (hij : i ≠ j) :
    before l i j = true ∨ before l j i = true := by
  induction l with
  | nil => cases hi
  | cons x xs ih =>
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem,
      decide_eq_true_eq]
    rw [List.mem_cons] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hij
    · exact .inl (.inl ⟨rfl, hj⟩)
    · exact .inr (.inl ⟨rfl, hi⟩)
    · rcases ih hi hj with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

theorem before_trans {l : List Nat} (hl : l.Nodup) {i j k : Nat} (h1 : before l i j = true)
    (h2 : before l j k = true) : before l i k = true := by
  induction l with
  | nil => simp [before] at h1
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem,
      decide_eq_true_eq] at *
    rcases h1 with ⟨rfl, h1⟩ | h1 <;> rcases h2 with ⟨rfl, h2⟩ | h2
    · exact absurd h1 hl.1
    · exact .inl ⟨rfl, (mem_before h2).2⟩
    · exact absurd (mem_before h1).2 hl.1
    · exact .inr (ih hl.2 h1 h2)

/-- `rai[asmo] = ((A&W) -> (A&W)) & mutordatom`: the scoped modification order relates exactly the
mutually-ordered atomic writes. -/
theorem rai_asmo_iff (h : ex.WellFormed) {i j : Nat} :
    Rel.rai ex.asmo i j ↔ ((ex.A ∩ ex.W) ×ˢ (ex.A ∩ ex.W)) i j ∧ ex.mutordatom i j := by
  have symm : ∀ {i j}, ex.mutordatom i j → ex.mutordatom j i := by
    intro i j hm
    simp only [mutordatom, inscope, sameBytes, prel, isel, sameInstance,
      MemEvent.sameFootprint, MemEvent.overlaps, Rel.sdiff_apply, Rel.inter_apply, Rel.union_apply,
      Rel.cross_apply, Rel.id_apply, ESet.union_apply, Bool.and_eq_true, beq_iff_eq,
      Nat.beq_eq] at hm ⊢
    grind
  have hA : ∀ {i j}, ex.mutordatom i j → ex.A i ∧ ex.A j ∧ i ≠ j := by
    intro i j hm
    simp only [mutordatom, Rel.sdiff_apply, Rel.inter_apply, Rel.cross_apply, Rel.id_apply] at hm
    exact ⟨hm.1.1.2.1, hm.1.1.2.2, hm.2⟩
  constructor
  · rintro (⟨⟨_, hb⟩, hm⟩ | ⟨⟨_, hb⟩, hm⟩)
    · have hm' := hA hm
      exact ⟨⟨⟨hm'.1, h.coWrites _ (mem_before hb.2.2).1⟩, hm'.2.1, h.coWrites _ (mem_before hb.2.2).2⟩, hm⟩
    · have hm' := hA hm
      exact ⟨⟨⟨hm'.2.1, h.coWrites _ (mem_before hb.2.2).2⟩, hm'.1, h.coWrites _ (mem_before hb.2.2).1⟩,
        symm hm⟩
  · rintro ⟨⟨⟨hai, hwi⟩, haj, hwj⟩, hm⟩
    have hs : ex.sloc i j := by
      have := hm.1.1.1.1
      simp only [sameBytes, prel, MemEvent.sameFootprint, Bool.and_eq_true] at this
      exact ⟨this.1, this.2.1, this.2.2.1.1⟩
    rcases before_total (h.coTotal i hwi.1 hwi.2) (h.coTotal j hwj.1 hwj.2) (hA hm).2.2 with hb | hb
    · exact .inl ⟨⟨hs, hwi.1, hwj.1, hb⟩, hm⟩
    · exact .inr ⟨⟨sloc_symm hs, hwj.1, hwi.1, hb⟩, symm hm⟩

/-- `strict_partial_order[asmo]`. -/
theorem asmo_strictOrder (h : ex.WellFormed) :
    (∀ i, ¬ ex.asmo i i) ∧ ∀ i j k, ex.asmo i j → ex.asmo j k → ex.asmo i k :=
  ⟨fun i hi => hi.2.2 rfl, fun i j k h1 h2 =>
    Classical.byContradiction fun h3 => h.asmoTrans i k ⟨⟨j, h1, h2⟩, h3⟩⟩

end Exec

end LeanSpv.Memory
