import LeanSpv.Binary.RoundTrip
import LeanSpv.Grammar.Generated
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Building SPIR-V modules (`LeanSpv.Emit.Builder`)

A `ModuleBuilder` collects the sections of a module (§2.4 of the specification) as instructions whose
results and operands are *names* of an arbitrary type `ν` instead of numbers. `declare` adds an
instruction only if its name is new; with the structure of a type as the name of its `OpType*`
instruction, no type is ever declared twice.

`buildRawModule` lays the sections out in order and numbers the results `1, 2, 3, …` as they occur.
It refuses duplicate names, undefined names, instructions that do not fit their grammar entry, and
modules beyond the universal limits. `LeanSpv.Emit.ValidEmit` proves what it returns.
-/

namespace LeanSpv.Emit

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary

/-- An operand. -/
inductive Arg (ν : Type) where
  | ref (x : ν)
  | word (w : UInt32)
  | str (s : String)
  deriving Repr, Inhabited, DecidableEq

/-- An instruction over names. Result type and result come first in the encoding. -/
structure SInst (ν : Type) where
  op     : Opcode
  type   : Option ν := none
  result : Option ν := none
  args   : List (Arg ν) := []
  deriving Repr, Inhabited

/-- SPIR-V versions, as header words. -/
inductive Version where
  /-- SPIR-V 1.5, for Vulkan 1.2. -/
  | v1_5
  /-- SPIR-V 1.6, for Vulkan 1.3. -/
  | v1_6
  deriving DecidableEq, Repr, Inhabited

def Version.toWord : Version → UInt32
  | .v1_5 => 0x00010500
  | .v1_6 => 0x00010600

structure ModuleBuilder (ν : Type) [BEq ν] [Hashable ν] where
  version        : Version := .v1_5
  capabilities   : Array (SInst ν) := #[]
  extensions     : Array (SInst ν) := #[]
  extInstImports : Array (SInst ν) := #[]
  memoryModel    : Array (SInst ν) := #[]
  entryPoints    : Array (SInst ν) := #[]
  executionModes : Array (SInst ν) := #[]
  names          : Array (SInst ν) := #[]
  annotations    : Array (SInst ν) := #[]
  /-- Types, constants and global variables. -/
  globals        : Array (SInst ν) := #[]
  functions      : Array (SInst ν) := #[]
  /-- Names declared by `declare` and `importSet`. -/
  declared       : Std.HashSet ν := {}
  capSet         : List Capability := []

namespace ModuleBuilder

variable {ν : Type} [BEq ν] [Hashable ν]

def addCapability (b : ModuleBuilder ν) (c : Capability) : ModuleBuilder ν :=
  if b.capSet.contains c then b
  else { b with
    capSet := c :: b.capSet
    capabilities := b.capabilities.push { op := .OpCapability, args := [.word c.toWord] } }

/-- Import an extended instruction set, once. -/
def importSet (b : ModuleBuilder ν) (x : ν) (set : String) : ModuleBuilder ν :=
  if b.declared.contains x then b
  else { b with
    declared := b.declared.insert x
    extInstImports := b.extInstImports.push { op := .OpExtInstImport, result := some x, args := [.str set] } }

/-- Add a type, constant or global variable, once. What it refers to must have been added before. -/
def declare (b : ModuleBuilder ν) (x : ν) (op : Opcode) (type : Option ν := none)
    (args : List (Arg ν) := []) : ModuleBuilder ν :=
  if b.declared.contains x then b
  else { b with
    declared := b.declared.insert x
    globals := b.globals.push { op, type, result := some x, args } }

def annotate (b : ModuleBuilder ν) (op : Opcode) (args : List (Arg ν)) : ModuleBuilder ν :=
  { b with annotations := b.annotations.push { op, args } }

def name (b : ModuleBuilder ν) (x : ν) (s : String) : ModuleBuilder ν :=
  { b with names := b.names.push { op := .OpName, args := [.ref x, .str s] } }

def push (b : ModuleBuilder ν) (i : SInst ν) : ModuleBuilder ν :=
  { b with functions := b.functions.push i }

/-- All instructions, in the order of §2.4. -/
def insts (b : ModuleBuilder ν) : List (SInst ν) :=
  (b.capabilities ++ b.extensions ++ b.extInstImports ++ b.memoryModel ++ b.entryPoints ++
    b.executionModes ++ b.names ++ b.annotations ++ b.globals ++ b.functions).toList

end ModuleBuilder

/-! ## Assembling -/

inductive BuildError (ν : Type) where
  /-- The instruction has a result (type) and its opcode none, or the other way round. -/
  | shape (op : Opcode)
  | duplicate (x : ν)
  | undefined (op : Opcode) (x : ν)
  | tooLong (op : Opcode) (words : Nat)
  /-- More ids than the universal limit of 4,194,303. -/
  | tooManyIds (n : Nat)
  deriving Repr, Inhabited

/-- Universal limit on the id bound. -/
def maxBound : Nat := 0x3FFFFF

/-- A string literal: UTF-8, closed by a zero byte and padded to whole words, first byte lowest. -/
def stringWords (s : String) : List UInt32 :=
  let bs := s.toUTF8
  (List.range (bs.size / 4 + 1)).map fun i =>
    (List.range 4).foldl (fun w j =>
      w ||| ((if h : 4 * i + j < bs.size then bs[4 * i + j].toUInt32 else 0) <<< (8 * j).toUInt32)) 0

section
variable {ν : Type} [BEq ν] [Hashable ν]

/-- Number the results from `n`. -/
def numberFrom (n : Nat) (env : Std.HashMap ν Id) : List (SInst ν) → Except (BuildError ν) (Std.HashMap ν Id)
  | [] => .ok env
  | i :: is => match i.result with
    | none => numberFrom n env is
    | some x =>
      if env.contains x then .error (.duplicate x)
      else numberFrom (n + 1) (env.insert x (.ofNat n)) is

def resolve (env : Std.HashMap ν Id) (op : Opcode) (x : ν) : Except (BuildError ν) UInt32 :=
  match env[x]? with
  | some i => .ok i
  | none => .error (.undefined op x)

def argWords (env : Std.HashMap ν Id) (op : Opcode) : List (Arg ν) → Except (BuildError ν) (List UInt32)
  | [] => .ok []
  | a :: as => do
    let ws ← match a with
      | .ref x => (resolve env op x).map ([·])
      | .word w => .ok [w]
      | .str s => .ok (stringWords s)
    return ws ++ (← argWords env op as)

def typeWords (env : Std.HashMap ν Id) (op : Opcode) : Option ν → Except (BuildError ν) (List UInt32)
  | none => .ok []
  | some t => match resolve env op t with
    | .error e => .error e
    | .ok i => .ok [i]

/-- The words of an instruction whose result, if it has one, is `id`. -/
def encodeInst (env : Std.HashMap ν Id) (id : Id) (i : SInst ν) : Except (BuildError ν) RawInst :=
  if i.type.isSome = i.op.hasResultType ∧ i.result.isSome = i.op.hasResultId then
    match typeWords env i.op i.type, argWords env i.op i.args with
    | .ok type, .ok args =>
      let words := type ++ ((if i.result.isSome then [id] else []) ++ args)
      if words.length + 1 < 65536 then .ok ⟨i.op.toWord, words.toArray⟩
      else .error (.tooLong i.op (words.length + 1))
    | .error e, _ => .error e
    | _, .error e => .error e
  else .error (.shape i.op)

/-- Encode the instructions; results are numbered from `n`. Returns the first unused number. -/
def encodeFrom (env : Std.HashMap ν Id) (n : Nat) (acc : Array RawInst) :
    List (SInst ν) → Except (BuildError ν) (Nat × Array RawInst)
  | [] => .ok (n, acc)
  | i :: is => match encodeInst env (.ofNat n) i with
    | .error e => .error e
    | .ok r => encodeFrom env (if i.result.isSome then n + 1 else n) (acc.push r) is

/-- The generator word: no tool of ours is registered with Khronos. -/
def generator : UInt32 := 0

/-- The module of a builder. -/
def ModuleBuilder.buildRawModule (b : ModuleBuilder ν) : Except (BuildError ν) RawModule :=
  match numberFrom 1 {} b.insts with
  | .error e => .error e
  | .ok env => match encodeFrom env 1 #[] b.insts with
    | .error e => .error e
    | .ok (n, insts) =>
      if n ≤ maxBound then
        .ok ⟨{ version := b.version.toWord, generator, bound := .ofNat n, schema := 0 }, insts⟩
      else .error (.tooManyIds n)

end

end LeanSpv.Emit
