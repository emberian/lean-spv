import LeanSpv.Binary.Decode
import LeanSpv.Grammar.Generated
import LeanSpv.Grammar.ResultPositions
import LeanSpv.Core.IdMap

/-!
# Operands, read off the grammar

Splits the operand words of a `RawInst` according to its grammar entry. This is what separates ids
from literals, so every id check in `LeanSpv.Binary.Validate` rests on it.
-/

namespace LeanSpv.Binary

open LeanSpv.Core LeanSpv.Grammar

/-- One operand and the words it occupies. Composite kinds appear as their components. -/
structure Operand where
  kind  : OperandKind
  words : List UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Capability requirements of an operand: one capability from every list must be declared. -/
def Operand.capabilities (o : Operand) : List (List Capability) :=
  match o.words with
  | w :: _ => o.kind.enumCaps w
  | [] => []

inductive OperandError where
  /-- The words ran out before a mandatory operand. -/
  | missing (kind : OperandKind)
  /-- Words are left over after the last operand. -/
  | extra (count : Nat)
  | undeclared (kind : OperandKind) (word : UInt32)
  | unterminatedString
  /-- A literal needs more words than remain. -/
  | truncatedLiteral (needed available : Nat)
  /-- The width of a literal depends on a type that is not a declared numeric type. -/
  | unknownLiteralWidth
  deriving DecidableEq, Repr, Inhabited

instance : ToString OperandError where
  toString
    | .missing k => s!"missing operand of kind {k}"
    | .extra n => s!"{n} words left over after the last operand"
    | .undeclared k w => s!"{w} is not a declared {k}"
    | .unterminatedString => "string literal has no terminating zero byte"
    | .truncatedLiteral n a => s!"literal needs {n} words, but {a} remain"
    | .unknownLiteralWidth => "literal width depends on an id without a declared numeric type"

/-- Does one of the four bytes of `w` equal zero? The first such word ends a string literal. -/
def hasZeroByte (w : UInt32) : Bool :=
  w &&& 0xff == 0 || w &&& 0xff00 == 0 || w &&& 0xff0000 == 0 || w &&& 0xff000000 == 0

/-- Text of a string literal: the bytes before the first zero byte, as UTF-8. -/
def literalString? (ws : List UInt32) : Option String :=
  let bytes := (wordsToBytesLE ws.toArray).data.toList.takeWhile (· != 0)
  String.fromUTF8? ⟨bytes.toArray⟩

/-- For an operand of kind `k` starting at `w :: ws`: how many words of `ws` belong to it, and which
operands its value brings along. `width` is the size of a number whose type is given elsewhere. -/
def scanOperand (width : Nat) (k : OperandKind) (w : UInt32) (ws : List UInt32) :
    Except OperandError (Nat × List OperandSpec) :=
  match k with
  | .LiteralString =>
    if hasZeroByte w then .ok (0, [])
    else match ws.findIdx? hasZeroByte with
      | some n => .ok (n + 1, [])
      | none => .error .unterminatedString
  | .LiteralContextDependentNumber =>
    if ws.length + 1 < width then .error (.truncatedLiteral width (ws.length + 1))
    else .ok (width - 1, [])
  | .LiteralSpecConstantOpInteger =>
    match if w < 0x10000 then Opcode.ofWord? w.toUInt16 else none with
    | some o => .ok (0, o.operands.filter fun s => s.kind != .IdResultType && s.kind != .IdResult)
    | none => .error (.undeclared k w)
  | k =>
    match k.category with
    | .ValueEnum | .BitEnum =>
      match k.enumParams? w with
      | some ps => .ok (0, ps)
      | none => .error (.undeclared k w)
    | _ => .ok (0, [])

/-- First component of a kind and the rest. The case labels of `OpSwitch` are the only
`PairLiteralIntegerIdRef` operands, and take the width of the selector. -/
def splitKind (k : OperandKind) : OperandKind × List OperandKind :=
  match k with
  | .PairLiteralIntegerIdRef => (.LiteralContextDependentNumber, [.IdRef])
  | k => match k.bases with
    | [] => (k, [])
    | b :: bs => (b, bs)

/-- Match `ws` against `specs`, appending operands to `acc`. -/
def parseOperandsFrom (width : Nat) (specs : List OperandSpec) (ws : List UInt32)
    (acc : Array Operand) : Except OperandError (Array Operand) :=
  match specs, ws with
  | specs, [] => match specs.find? (·.quant = .one) with
    | some s => .error (.missing s.kind)
    | none => .ok acc
  | [], _ :: ws => .error (.extra (ws.length + 1))
  | s :: specs, w :: ws =>
    let (k, more) := splitKind s.kind
    match scanOperand width k w ws with
    | .error e => .error e
    | .ok (n, params) =>
      parseOperandsFrom width
        (params ++ more.map (⟨·, .one, s.name⟩) ++ if s.quant = .many then s :: specs else specs)
        (ws.drop n) (acc.push ⟨k, w :: ws.take n⟩)
termination_by ws.length
decreasing_by simp; omega

/-- The operands partition the words: nothing is dropped, duplicated or reordered. -/
theorem parseOperandsFrom_words {width : Nat} {specs : List OperandSpec} {ws : List UInt32}
    {acc out : Array Operand} (h : parseOperandsFrom width specs ws acc = .ok out) :
    out.toList.flatMap (·.words) = acc.toList.flatMap (·.words) ++ ws := by
  fun_induction parseOperandsFrom width specs ws acc <;> simp_all

/-! ## Typed instructions -/

/-- An instruction with its opcode and operands resolved against the grammar. -/
structure Inst where
  raw      : RawInst
  op       : Opcode
  operands : Array Operand
  deriving DecidableEq, Repr, Inhabited

namespace Inst

/-- `op` and `operands` are a reading of `raw`. -/
structure Faithful (i : Inst) : Prop where
  opcode   : i.op.toWord = i.raw.opcode
  operands : i.operands.toList.flatMap (·.words) = i.raw.operands.toList

/-- The validator asks for ids all the time, and the kernel walks a list much faster than an array. -/
def firstOfKind? (i : Inst) (k : OperandKind) : Option UInt32 :=
  i.operands.toList.findSome? fun o => if o.kind = k then o.words.head? else none

def resultId? (i : Inst) : Option Id := i.firstOfKind? .IdResult
def resultType? (i : Inst) : Option Id := i.firstOfKind? .IdResultType

/-- Ids the instruction refers to, in order, without the one it defines. -/
def usedIds (i : Inst) : List Id :=
  i.operands.toList.flatMap fun o =>
    if o.kind.category = .Id ∧ o.kind ≠ .IdResult then o.words else []

/-- An id other than the result and its type. The kernel evaluates this once for each kind. -/
def isArg (k : OperandKind) : Bool := decide (k.category = .Id ∧ k ≠ .IdResult ∧ k ≠ .IdResultType)

/-- Ids it refers to other than its result type. -/
def argIds (i : Inst) : List Id := i.operands.toList.flatMap fun ⟨k, ws⟩ => bif isArg k then ws else []

/-- The id that fixes the width of the instruction's type-dependent literals: the type of a constant
or the selector of a switch. -/
def widthId? (i : Inst) : Option Id :=
  match i.op with
  | .OpConstant | .OpSpecConstant | .OpSwitch => i.raw.operands[0]?
  | _ => none

def string? (i : Inst) : Option String :=
  i.operands.findSome? fun o => if o.kind = .LiteralString then literalString? o.words else none

end Inst

/-- `f i.op`, with the opcode taken out of the instruction first. The kernel then computes `f` once for each opcode, and not
again for every instruction: it recognizes the constructor, but not the unevaluated term `i.op`. -/
def onOp {α : Type} (f : Opcode → α) : Inst → α
  | ⟨_, o, _⟩ => f o

@[simp] theorem onOp_apply {α : Type} (f : Opcode → α) (i : Inst) : onOp f i = f i.op := rfl

/-- What fixes the width of type-dependent literals, for a whole module. -/
structure WidthEnv where
  /-- Words per literal of each numeric type. -/
  numeric : IdMap Nat := {}
  /-- Type of each typed result. -/
  typeOf  : IdMap Id := {}

namespace WidthEnv

/-- Record what one raw instruction declares. No operand need be parsed: result type, result id and
the width of a numeric type stand at fixed positions (`LeanSpv.Grammar.ResultPositions`,
`typeInst_result`). -/
def add (env : WidthEnv) (i : RawInst) : WidthEnv :=
  match Opcode.ofWord? i.opcode with
  | none => env
  | some o =>
    match i.operands[0]?, i.operands[1]? with
    | some a, some b =>
      if o = .OpTypeInt ∨ o = .OpTypeFloat then
        { env with numeric := env.numeric.insert a (max 1 ((b.toNat + 31) / 32)) }
      else if o.hasResultType then { env with typeOf := env.typeOf.insert b a }
      else env
    | _, _ => env

/-- Collect the declarations of all instructions, wherever they stand. -/
def ofRawInsts (is : Array RawInst) : WidthEnv := is.foldl add {}

/-- Words per type-dependent literal of an instruction; 1 for the instructions that have none. -/
def width? (env : WidthEnv) (o : Opcode) (ws : Array UInt32) : Option Nat :=
  match o with
  | .OpConstant | .OpSpecConstant => ws[0]?.bind (env.numeric[·]?)
  | .OpSwitch => (ws[0]?.bind (env.typeOf[·]?)).bind (env.numeric[·]?)
  | _ => some 1

end WidthEnv

inductive InstError where
  | unknownOpcode (word : UInt16)
  | operand (op : Opcode) (error : OperandError)
  deriving DecidableEq, Repr, Inhabited

instance : ToString InstError where
  toString
    | .unknownOpcode w => s!"opcode {w} is not in the grammar"
    | .operand o e => s!"{o}: {e}"

def typeInst (env : WidthEnv) (i : RawInst) : Except InstError Inst :=
  match Opcode.ofWord? i.opcode with
  | none => .error (.unknownOpcode i.opcode)
  | some o =>
    match env.width? o i.operands with
    | none => .error (.operand o .unknownLiteralWidth)
    | some width =>
      match parseOperandsFrom width o.operands i.operands.toList #[] with
      | .error e => .error (.operand o e)
      | .ok ops => .ok ⟨i, o, ops⟩

/-- Type a stream in a fixed environment; an error carries the index of the instruction. -/
def typeInstsFrom (env : WidthEnv) (is : List RawInst) (acc : Array Inst) :
    Except (Nat × InstError) (Array Inst) :=
  match is with
  | [] => .ok acc
  | i :: is =>
    match typeInst env i with
    | .error e => .error (acc.size, e)
    | .ok j => typeInstsFrom env is (acc.push j)

def typeInsts (is : Array RawInst) : Except (Nat × InstError) (Array Inst) :=
  typeInstsFrom (.ofRawInsts is) is.toList #[]

theorem typeInst_sound {env : WidthEnv} {i : RawInst} {j : Inst} (h : typeInst env i = .ok j) :
    j.raw = i ∧ j.Faithful := by
  unfold typeInst at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i o ho _ _ _ _ ops hops
  cases h
  exact ⟨rfl, Opcode.toWord_of_ofWord? ho, by simpa using parseOperandsFrom_words hops⟩

/-! ### Fixed positions -/

theorem parseOperandsFrom_prefix {width : Nat} {specs : List OperandSpec} {ws : List UInt32}
    {acc out : Array Operand} (h : parseOperandsFrom width specs ws acc = .ok out) :
    acc.toList <+: out.toList := by
  fun_induction parseOperandsFrom width specs ws acc with
  | case2 => cases h; exact List.prefix_rfl
  | case1 | case3 => simp at h
  | case4 => simp_all
  | case5 =>
    rename_i ih
    exact List.IsPrefix.trans (by simp) (ih h)

/-- The result type and result id of a typed instruction are its first two raw operand words, which
is where `WidthEnv.add` reads them. -/
theorem typeInst_result {env : WidthEnv} {i : RawInst} {j : Inst} (h : typeInst env i = .ok j)
    (ht : j.op.hasResultType = true) :
    j.resultType? = i.operands[0]? ∧ j.resultId? = i.operands[1]? ∧ 2 ≤ i.operands.size := by
  unfold typeInst at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i width _
  split at h
  · simp at h
  rename_i ops hops
  cases h
  obtain ⟨n, m, rest, hspec⟩ := Opcode.operands_of_hasResultType ht
  rw [hspec] at hops
  have scanT : ∀ w ws, scanOperand width .IdResultType w ws = .ok (0, []) := fun _ _ => rfl
  have scanR : ∀ w ws, scanOperand width .IdResult w ws = .ok (0, []) := fun _ _ => rfl
  have splitT : splitKind .IdResultType = (.IdResultType, []) := rfl
  have splitR : splitKind .IdResult = (.IdResult, []) := rfl
  match hws : i.operands.toList with
  | [] => simp [hws, parseOperandsFrom] at hops
  | [a] => simp [hws, parseOperandsFrom, splitT, scanT] at hops
  | a :: b :: ws =>
    rw [hws, parseOperandsFrom] at hops
    simp only [splitT, scanT] at hops
    simp only [List.drop_zero, List.map_nil, List.nil_append, List.take_zero, reduceCtorEq,
      ite_false] at hops
    rw [parseOperandsFrom] at hops
    simp only [splitR, scanR] at hops
    obtain ⟨tail, htail⟩ := parseOperandsFrom_prefix hops
    have harr : i.operands = (a :: b :: ws).toArray := by rw [← hws]
    refine ⟨?_, ?_, ?_⟩
    · simp [Inst.resultType?, Inst.firstOfKind?, ← htail, harr]
    · simp [Inst.resultId?, Inst.firstOfKind?, ← htail, harr]
    · simp [harr]

theorem typeInstsFrom_sound {env : WidthEnv} {is : List RawInst} {acc out : Array Inst}
    (h : typeInstsFrom env is acc = .ok out) (hacc : ∀ j ∈ acc, j.Faithful) :
    out.toList.map (·.raw) = acc.toList.map (·.raw) ++ is ∧ ∀ j ∈ out, j.Faithful := by
  induction is generalizing acc with
  | nil => simp only [typeInstsFrom, Except.ok.injEq] at h; subst h; simpa using hacc
  | cons i is ih =>
    simp only [typeInstsFrom] at h
    split at h
    · simp at h
    rename_i j hj
    have hs := typeInst_sound hj
    have := ih h (by
      intro k hk
      rcases Array.mem_push.mp hk with hk | rfl
      · exact hacc k hk
      · exact hs.2)
    refine ⟨?_, this.2⟩
    rw [this.1]; simp [hs.1]

/-- Typing changes no instruction, and every opcode and operand is a reading of the raw words. -/
theorem typeInsts_sound {is : Array RawInst} {out : Array Inst} (h : typeInsts is = .ok out) :
    out.toList.map (·.raw) = is.toList ∧ ∀ j ∈ out, j.Faithful := by
  simpa using typeInstsFrom_sound h (by simp)

/-- The two sets of memory operands `OpCopyMemory` can have, for the target and for the source. Without the second, the
first applies to both. -/
def splitMemoryOperands : List UInt32 → List UInt32 × List UInt32
  | [] => ([], [])
  | mask :: rest =>
    let n := (if mask &&& 2 != 0 then 1 else 0) + (if mask &&& 8 != 0 then 1 else 0) + if mask &&& 0x10 != 0 then 1 else 0
    (mask :: rest.take n, rest.drop n)

#leanspv_verify_axioms parseOperandsFrom_words
#leanspv_verify_axioms typeInst_result
#leanspv_verify_axioms typeInsts_sound

end LeanSpv.Binary
