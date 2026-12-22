import LeanSpv.Grammar.Generated.OpcodeOperands

/-!
# Result type and result id come first

For every instruction of the grammar with a result type, words 0 and 1 of its operands are the
result type and the result id. `OpTypeInt` and `OpTypeFloat` start with the result id and the width.
So types and definitions can be read off raw words before any operand is parsed.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace LeanSpv.Grammar.Opcode

/-- `operands` starts with a mandatory result type and result id. -/
def startsWithTypedResult (o : Opcode) : Bool :=
  match o.operands with
  | ⟨.IdResultType, .one, _⟩ :: ⟨.IdResult, .one, _⟩ :: _ => true
  | _ => false

theorem hasResultType_eq (o : Opcode) : o.hasResultType = o.startsWithTypedResult := by
  cases o <;> rfl

theorem operands_of_hasResultType {o : Opcode} (h : o.hasResultType = true) :
    ∃ n m rest, o.operands = ⟨.IdResultType, .one, n⟩ :: ⟨.IdResult, .one, m⟩ :: rest := by
  rw [hasResultType_eq, startsWithTypedResult] at h
  split at h
  · rename_i n m rest heq; exact ⟨n, m, rest, heq⟩
  · simp at h

theorem operands_OpTypeInt : Opcode.OpTypeInt.operands =
    [⟨.IdResult, .one, ""⟩, ⟨.LiteralInteger, .one, "Width"⟩, ⟨.LiteralInteger, .one, "Signedness"⟩] :=
  rfl

theorem operands_OpTypeFloat : Opcode.OpTypeFloat.operands =
    [⟨.IdResult, .one, ""⟩, ⟨.LiteralInteger, .one, "Width"⟩,
      ⟨.FPEncoding, .optional, "Floating Point Encoding"⟩] := rfl

#leanspv_verify_axioms operands_of_hasResultType

end LeanSpv.Grammar.Opcode
