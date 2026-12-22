import LeanSpv.Binary.Words

/-!
# Encoding a module to words and bytes
-/

namespace LeanSpv.Binary

open LeanSpv.Core

/-- First word of an instruction: word count in the high half, opcode in the low half. -/
def instHeader (wordCount : Nat) (opcode : UInt16) : UInt32 :=
  (UInt32.ofNat wordCount <<< 16) ||| opcode.toUInt32

def encodeInst (i : RawInst) : Array UInt32 :=
  #[instHeader (i.operands.size + 1) i.opcode] ++ i.operands

def encodeHeader (h : RawHeader) : Array UInt32 :=
  #[spirvMagic, h.version, h.generator, h.bound, h.schema]

/-- Encode any module. The result decodes back to `m` when `RawModuleWf m`; an instruction of
65536 words or more has no SPIR-V encoding, and `encodeModule?` refuses it. -/
def encodeWords (m : RawModule) : Array UInt32 :=
  m.insts.foldl (fun out i => out.push (instHeader (i.operands.size + 1) i.opcode) ++ i.operands)
    (encodeHeader m.header)

/-- What the binary format can represent: a nonzero id bound, the reserved schema word zero, and
every instruction short enough for its 16-bit word count. -/
structure RawModuleWf (m : RawModule) : Prop where
  bound_pos : 0 < m.header.bound
  schema_eq : m.header.schema = 0
  inst_size : ∀ i ∈ m.insts, i.operands.size + 1 < 65536

instance (m : RawModule) : Decidable (RawModuleWf m) :=
  decidable_of_iff
    (0 < m.header.bound ∧ m.header.schema = 0 ∧ ∀ i ∈ m.insts, i.operands.size + 1 < 65536)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

def encodeModule? (m : RawModule) : Option (Array UInt32) :=
  if RawModuleWf m then some (encodeWords m) else none

def encodeBytes (e : ByteOrder) (m : RawModule) : ByteArray :=
  wordsToBytes e (encodeWords m)

end LeanSpv.Binary
