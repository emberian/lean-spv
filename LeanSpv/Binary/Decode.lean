import LeanSpv.Binary.Words

/-!
# Decoding words and bytes to a module
-/

namespace LeanSpv.Binary

open LeanSpv.Core

/-- Why a binary was refused. Offsets are word indices from the start of the file. -/
inductive DecodeError where
  /-- The file size is not a multiple of four. -/
  | unalignedSize (bytes : Nat)
  /-- Fewer than five words. -/
  | truncatedHeader (words : Nat)
  | badMagic (word : UInt32)
  | zeroBound
  | nonzeroSchema (word : UInt32)
  | zeroWordCount (offset : Nat)
  /-- An instruction claims `wordCount` words but only `available` remain. -/
  | truncatedInst (offset wordCount available : Nat)
  deriving DecidableEq, Repr, Inhabited

instance : ToString DecodeError where
  toString
    | .unalignedSize n => s!"file size {n} is not a multiple of 4 bytes"
    | .truncatedHeader n => s!"file has {n} words, but the header needs 5"
    | .badMagic w => s!"word 0 is {w}, not the SPIR-V magic number"
    | .zeroBound => "id bound is 0"
    | .nonzeroSchema w => s!"schema word is {w}, but must be 0"
    | .zeroWordCount o => s!"instruction at word {o} has word count 0"
    | .truncatedInst o c a => s!"instruction at word {o} claims {c} words, but {a} remain"

def headerWordCount (w : UInt32) : Nat := (w >>> 16).toNat
def headerOpcode (w : UInt32) : UInt16 := w.toUInt16

/-- Decode the instructions from word `pos` to the end, appending to `acc`. -/
def decodeFrom (ws : Array UInt32) (pos : Nat) (acc : Array RawInst) :
    Except DecodeError (Array RawInst) :=
  if h : pos < ws.size then
    let wc := headerWordCount ws[pos]
    if hz : wc = 0 then .error (.zeroWordCount pos)
    else if ws.size < pos + wc then .error (.truncatedInst pos wc (ws.size - pos))
    else decodeFrom ws (pos + wc) (acc.push ⟨headerOpcode ws[pos], ws.extract (pos + 1) (pos + wc)⟩)
  else .ok acc
termination_by ws.size - pos

def decodeWords (ws : Array UInt32) : Except DecodeError RawModule :=
  if h : ws.size < 5 then .error (.truncatedHeader ws.size)
  else if ws[0] ≠ spirvMagic then .error (.badMagic ws[0])
  else if ws[3] = 0 then .error .zeroBound
  else if ws[4] ≠ 0 then .error (.nonzeroSchema ws[4])
  else (decodeFrom ws 5 #[]).map fun insts => ⟨⟨ws[1], ws[2], ws[3], ws[4]⟩, insts⟩

/-- Decode a file, detecting its byte order. A file without a magic number in either order is read
as little-endian, so the error shows its first word. -/
def decodeBytes (bs : ByteArray) : Except DecodeError (ByteOrder × RawModule) :=
  if bs.size % 4 ≠ 0 then .error (.unalignedSize bs.size)
  else
    let e := (detectByteOrder bs).getD .little
    (decodeWords (bytesToWords e bs)).map (e, ·)

end LeanSpv.Binary
