import LeanSpv.Core.AxiomGate

/-!
# Shared Core Interface Types for `LeanSpv` (`LeanSpv.Core.Types`)

Single-source foundational types shared across all four `LeanSpv` subsystems:
1. **`LeanSpv.Grammar` & `LeanSpv.Binary`**: Machine-generated Khronos SPIR-V 1.6 instruction/operand
   tables (`vendor/khronos/spirv.core.grammar.json`) and binary `.spv` (`Array UInt32`) codec.
2. **`LeanSpv.Cfg`**: SPIR-V §3.11 structured control-flow & dominance/merge validation
   (`OpSelectionMerge`, `OpLoopMerge`, `OpPhi`), porting Klimis, Wickerson & Donaldson (POPL 2023,
   `vendor/imperial-popl23/StructuredDominanceCFG.als`).
3. **`LeanSpv.Simt`**: Multi-wave / subgroup operational semantics with Dynamic Basic Blocks,
   subgroup collectives (`OpGroupNonUniform*`), and true SPIR-V undefined-behavior trapping, porting
   Chen, Rehman, Martínez & Sorensen (`SIMT-Step`, PLDI 2026, `vendor/simt-step-pldi26/`).
4. **`LeanSpv.Memory`**: Official Khronos Vulkan + SPIR-V scoped weak memory consistency model
   (availability/visibility domain chains, scopes, storage classes, control barriers, atomics, and DRF),
   porting `vendor/khronos/spirv.als` (CC-BY 4.0) and `vendor/dat3m/vulkan*.cat` (MIT).
-/

namespace LeanSpv.Core

/-- Khronos SPIR-V magic number (`0x07230203`). -/
def spirvMagic : UInt32 := 0x07230203

/-- SPIR-V SSA `<id>` (`UInt32`, strictly positive `1 .. bound - 1` in valid modules). -/
abbrev Id := UInt32

/-- Comparison of ids by their numbers, which the kernel computes in one step. The instance derived from
`DecidableEq UInt32` unfolds through several structures, and register lookups consist of little else. -/
instance : BEq UInt32 := ⟨fun a b => Nat.beq a.toNat b.toNat⟩

instance : LawfulBEq UInt32 where
  eq_of_beq h := UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
  rfl := Nat.beq_refl _

/-- Raw decoded SPIR-V instruction word slice before/alongside typed opcode projection:
    `wordCount = 1 + operands.size`, `opcode = w0 &&& 0xFFFF`. -/
structure RawInst where
  opcode   : UInt16
  operands : Array UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Raw decoded 5-word SPIR-V binary header + instruction stream. -/
structure RawHeader where
  version   : UInt32
  generator : UInt32
  bound     : UInt32
  schema    : UInt32
  deriving DecidableEq, Repr, Inhabited

structure RawModule where
  header : RawHeader
  insts  : Array RawInst
  deriving DecidableEq, Repr, Inhabited

/-- SPIR-V storage classes relevant to compute & Vulkan memory consistency
    (matching Khronos `spirv.core.grammar.json` discriminant values). -/
inductive StorageClass where
  | uniformConstant   -- 0
  | input             -- 1
  | uniform           -- 2
  | output            -- 3
  | workgroup         -- 4 (`shared` / LDS)
  | crossWorkgroup    -- 5
  | private_          -- 6 (thread-private)
  | function          -- 7 (thread-local function frame)
  | generic           -- 8
  | pushConstant      -- 9
  | atomicCounter     -- 10
  | image             -- 11
  | storageBuffer     -- 12 (`buffer` SSBO)
  | physicalStorageBuffer -- 5349 (`PhysicalStorageBuffer64`)
  | other (raw : UInt32)
  deriving DecidableEq, Repr, Inhabited

def StorageClass.toWord : StorageClass → UInt32
  | .uniformConstant       => 0
  | .input                 => 1
  | .uniform               => 2
  | .output                => 3
  | .workgroup             => 4
  | .crossWorkgroup        => 5
  | .private_              => 6
  | .function              => 7
  | .generic               => 8
  | .pushConstant          => 9
  | .atomicCounter         => 10
  | .image                 => 11
  | .storageBuffer         => 12
  | .physicalStorageBuffer => 5349
  | .other w               => w

def StorageClass.ofWord (w : UInt32) : StorageClass :=
  match w with
  | 0    => .uniformConstant
  | 1    => .input
  | 2    => .uniform
  | 3    => .output
  | 4    => .workgroup
  | 5    => .crossWorkgroup
  | 6    => .private_
  | 7    => .function
  | 8    => .generic
  | 9    => .pushConstant
  | 10   => .atomicCounter
  | 11   => .image
  | 12   => .storageBuffer
  | 5349 => .physicalStorageBuffer
  | _    => .other w

/-- Are accesses to this storage class private to one invocation (exempt from inter-thread races)? -/
def StorageClass.isInvocationPrivate : StorageClass → Bool
  | .function | .private_ | .input | .pushConstant | .uniformConstant => true
  | _ => false

/-- SPIR-V execution and memory scopes (`spirv.core.grammar.json` `Scope`, matching `spirv.als`). -/
inductive Scope where
  | crossDevice -- 0 (`System` / host+device)
  | device      -- 1 (`SCOPEDEV` in `spirv.als`)
  | queueFamily -- 5 (`SCOPEQF` in `spirv.als`)
  | workgroup   -- 2 (`SCOPEWG` in `spirv.als`)
  | subgroup    -- 3 (`SCOPESG` in `spirv.als`)
  | invocation  -- 4
  deriving DecidableEq, Repr, Inhabited

def Scope.toWord : Scope → UInt32
  | .crossDevice => 0
  | .device      => 1
  | .workgroup   => 2
  | .subgroup    => 3
  | .invocation  => 4
  | .queueFamily => 5

def Scope.ofWord? : UInt32 → Option Scope
  | 0 => some .crossDevice
  | 1 => some .device
  | 2 => some .workgroup
  | 3 => some .subgroup
  | 4 => some .invocation
  | 5 => some .queueFamily
  | _ => none

/-- SPIR-V `MemorySemantics` bitmask (`spirv.core.grammar.json` `MemorySemantics` & `spirv.als`). -/
structure MemSemMask where
  bits : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace MemSemMask

def none                   : MemSemMask := ⟨0x0000⟩
def acquire                : MemSemMask := ⟨0x0002⟩
def release                : MemSemMask := ⟨0x0004⟩
def acquireRelease         : MemSemMask := ⟨0x0008⟩
def sequentiallyConsistent : MemSemMask := ⟨0x0010⟩
def uniformMemory          : MemSemMask := ⟨0x0040⟩
def subgroupMemory         : MemSemMask := ⟨0x0080⟩
def workgroupMemory        : MemSemMask := ⟨0x0100⟩
def crossWorkgroupMemory   : MemSemMask := ⟨0x0200⟩
def atomicCounterMemory    : MemSemMask := ⟨0x0400⟩
def imageMemory            : MemSemMask := ⟨0x0800⟩
def outputMemory           : MemSemMask := ⟨0x1000⟩
def makeAvailable          : MemSemMask := ⟨0x2000⟩
def makeVisible            : MemSemMask := ⟨0x4000⟩
def volatile_              : MemSemMask := ⟨0x8000⟩

@[inline] def has (m flag : MemSemMask) : Bool := (m.bits &&& flag.bits) != 0
@[inline] def hasAcq (m : MemSemMask) : Bool := m.has acquire || m.has acquireRelease || m.has sequentiallyConsistent
@[inline] def hasRel (m : MemSemMask) : Bool := m.has release || m.has acquireRelease || m.has sequentiallyConsistent
@[inline] def hasAv  (m : MemSemMask) : Bool := m.has makeAvailable
@[inline] def hasVis (m : MemSemMask) : Bool := m.has makeVisible

/-- Does `m` order accesses to storage class `sc` under Vulkan/SPIR-V memory-semantics rules? -/
def coversStorageClass (m : MemSemMask) (sc : StorageClass) : Bool :=
  match sc with
  | .workgroup => m.has workgroupMemory
  | .storageBuffer | .physicalStorageBuffer | .uniform => m.has uniformMemory
  | .crossWorkgroup => m.has crossWorkgroupMemory
  | .atomicCounter => m.has atomicCounterMemory
  | .image => m.has imageMemory
  | .output => m.has outputMemory
  | _ => false

end MemSemMask

/-- Hierarchical compute thread coordinates `(queueFamily, workgroup, subgroup, lane)`. -/
structure ThreadId where
  queueFamily : Nat := 0
  workgroup   : Nat
  subgroup    : Nat
  lane        : Nat
  deriving DecidableEq, Repr, Inhabited

namespace ThreadId

/-- Scope equivalence relation (`sthd`, `ssg`, `swg`, `sqf`, `SCOPEDEV` in `spirv.als`). -/
def inSameScope (a b : ThreadId) : Scope → Prop
  | .invocation  => a = b
  | .subgroup    => a.queueFamily = b.queueFamily ∧ a.workgroup = b.workgroup ∧ a.subgroup = b.subgroup
  | .workgroup   => a.queueFamily = b.queueFamily ∧ a.workgroup = b.workgroup
  | .queueFamily => a.queueFamily = b.queueFamily
  | .device      => True
  | .crossDevice => True

end ThreadId

/-- Abstract byte-granular or element-granular non-private memory location `(storageClass, binding, byteAddr)`. -/
structure MemLoc where
  storageClass : StorageClass
  binding      : Nat
  byteAddr     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- SPIR-V `GroupOperation` for `OpGroupNonUniform*` subgroup collectives (`Reduce=0`, `InclusiveScan=1`,
    `ExclusiveScan=2`, `ClusteredReduce=3`). -/
inductive GroupOp where
  | reduce          -- 0
  | inclusiveScan   -- 1
  | exclusiveScan   -- 2
  | clusteredReduce -- 3
  deriving DecidableEq, Repr, Inhabited

/-- Kind of memory or synchronization event emitted by an invocation (`Simt`) and judged by `Memory.VulkanModel`. -/
inductive EventKind where
  | read  (loc : MemLoc) (byteWidth : Nat) (val : UInt64) (isAtomic : Bool)
  | write (loc : MemLoc) (byteWidth : Nat) (val : UInt64) (isAtomic : Bool)
  | rmw   (loc : MemLoc) (byteWidth : Nat) (readVal writtenVal : UInt64)
  | memoryBarrier
  | controlBarrier (dynamicInstance : Nat) (execScope : Scope)
  /-- `AVDEVICE` in `spirv.als`: device-domain availability operation issued outside any shader. -/
  | deviceAvail
  /-- `VISDEVICE` in `spirv.als`: device-domain visibility operation issued outside any shader. -/
  | deviceVis
  deriving DecidableEq, Repr, Inhabited

/-- One dynamic execution event in a Vulkan/SPIR-V candidate execution graph (`E` in `spirv.als`). -/
structure MemEvent where
  eid      : Nat
  thread   : ThreadId
  poIndex  : Nat
  kind     : EventKind
  memScope : Scope
  memSem   : MemSemMask
  isPriv   : Bool := false
  deriving DecidableEq, Repr, Inhabited

end LeanSpv.Core
