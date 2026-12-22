import LeanSpv.Lift.LiftModule
import LeanSpv.Vulkan.AllReduce

/-!
# The binary behind `AllReduce` (`LeanSpv.Vulkan.AllReduceBinary`)

`words` is `tests/fixtures/all_reduce.spv`, which the test suite compares with this file.
-/

namespace LeanSpv.Vulkan.AllReduce

open LeanSpv.Core LeanSpv.Binary LeanSpv.Lift

/-- `glslangValidator -V --target-env vulkan1.3 -S comp all_reduce.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 524299, 73, 0, 131089, 1, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622, 0, 1,
  589839, 5, 4, 1852399981, 0, 10, 16, 26, 60, 393232, 4, 17, 8, 1, 1, 196611, 2, 460, 262149, 4,
  1852399981, 0, 196613, 8, 105, 524293, 10, 1281322087, 1818321775, 1870032457, 1769234787, 1850306159,
  7890276, 196613, 12, 97, 196613, 14, 28233, 262150, 14, 0, 120, 196613, 16, 0, 262149, 26, 1953459315, 0,
  196613, 58, 7632207, 262150, 58, 0, 7173491, 196613, 60, 0, 262215, 10, 11, 29, 262215, 13, 6, 4, 262216,
  14, 0, 24, 327752, 14, 0, 35, 0, 196679, 14, 2, 262215, 16, 34, 0, 262215, 16, 33, 0, 262215, 57, 6, 4,
  262216, 58, 0, 25, 327752, 58, 0, 35, 0, 196679, 58, 2, 262215, 60, 34, 0, 262215, 60, 33, 1, 131091, 2,
  196641, 3, 2, 262165, 6, 32, 0, 262176, 7, 7, 6, 262176, 9, 1, 6, 262203, 9, 10, 1, 196637, 13, 6, 196638,
  14, 13, 262176, 15, 12, 14, 262203, 15, 16, 12, 262165, 17, 32, 1, 262187, 17, 18, 0, 262176, 20, 12, 6,
  262187, 6, 23, 24, 262172, 24, 6, 23, 262176, 25, 4, 24, 262203, 25, 26, 4, 262176, 29, 4, 6, 262187, 6,
  31, 2, 262187, 6, 32, 264, 262187, 6, 34, 1, 262187, 6, 40, 8, 262187, 6, 52, 16, 196637, 57, 6, 196638,
  58, 57, 262176, 59, 12, 58, 262203, 59, 60, 12, 262187, 6, 64, 4, 262167, 71, 6, 3, 393260, 71, 72, 40,
  34, 34, 327734, 2, 4, 0, 3, 131320, 5, 262203, 7, 8, 7, 262203, 7, 12, 7, 262205, 6, 11, 10, 196670, 8,
  11, 262205, 6, 19, 8, 393281, 20, 21, 16, 18, 19, 262205, 6, 22, 21, 196670, 12, 22, 262205, 6, 27, 8,
  262205, 6, 28, 12, 327745, 29, 30, 26, 27, 196670, 30, 28, 262368, 31, 31, 32, 262205, 6, 33, 8, 327878,
  6, 35, 33, 34, 327745, 29, 36, 26, 35, 262205, 6, 37, 36, 262205, 6, 38, 12, 327808, 6, 39, 38, 37,
  196670, 12, 39, 262205, 6, 41, 8, 327808, 6, 42, 40, 41, 262205, 6, 43, 12, 327745, 29, 44, 26, 42,
  196670, 44, 43, 262368, 31, 31, 32, 262205, 6, 45, 8, 327878, 6, 46, 45, 31, 327808, 6, 47, 40, 46,
  327745, 29, 48, 26, 47, 262205, 6, 49, 48, 262205, 6, 50, 12, 327808, 6, 51, 50, 49, 196670, 12, 51,
  262205, 6, 53, 8, 327808, 6, 54, 52, 53, 262205, 6, 55, 12, 327745, 29, 56, 26, 54, 196670, 56, 55,
  262368, 31, 31, 32, 262205, 6, 61, 8, 262205, 6, 62, 12, 262205, 6, 63, 8, 327878, 6, 65, 63, 64, 327808,
  6, 66, 52, 65, 327745, 29, 67, 26, 66, 262205, 6, 68, 67, 327808, 6, 69, 62, 68, 393281, 20, 70, 60, 18,
  61, 196670, 70, 69, 65789, 65592
]

def inst (op : Grammar.Opcode) (ops : List (Grammar.OperandKind × List UInt32)) : Inst :=
  ⟨⟨op.toWord, (ops.flatMap (·.2)).toArray⟩, op, (ops.map fun o => ⟨o.1, o.2⟩).toArray⟩

/-- What `validate` makes of `words`. -/
def view : ModuleView where
  header := ⟨67072, 524299, 73, 0⟩
  capabilities := [
    inst .OpCapability [(.Capability, [1])]]
  extensions := []
  extInstImports := [
    inst .OpExtInstImport [(.IdResult, [1]), (.LiteralString, [1280527431, 1685353262, 808793134, 0])]]
  memoryModel := inst .OpMemoryModel [(.AddressingModel, [0]), (.MemoryModel, [1])]
  entryPoints := [
    inst .OpEntryPoint [(.ExecutionModel, [5]), (.IdRef, [4]), (.LiteralString, [1852399981, 0]), (.IdRef, [10]), (.IdRef, [16]), (.IdRef, [26]), (.IdRef, [60])]]
  executionModes := [
    inst .OpExecutionMode [(.IdRef, [4]), (.ExecutionMode, [17]), (.LiteralInteger, [8]), (.LiteralInteger, [1]), (.LiteralInteger, [1])]]
  sources := [
    inst .OpSource [(.SourceLanguage, [2]), (.LiteralInteger, [460])]]
  names := [
    inst .OpName [(.IdRef, [4]), (.LiteralString, [1852399981, 0])],
    inst .OpName [(.IdRef, [8]), (.LiteralString, [105])],
    inst .OpName [(.IdRef, [10]), (.LiteralString, [1281322087, 1818321775, 1870032457, 1769234787, 1850306159, 7890276])],
    inst .OpName [(.IdRef, [12]), (.LiteralString, [97])],
    inst .OpName [(.IdRef, [14]), (.LiteralString, [28233])],
    inst .OpMemberName [(.IdRef, [14]), (.LiteralInteger, [0]), (.LiteralString, [120])],
    inst .OpName [(.IdRef, [16]), (.LiteralString, [0])],
    inst .OpName [(.IdRef, [26]), (.LiteralString, [1953459315, 0])],
    inst .OpName [(.IdRef, [58]), (.LiteralString, [7632207])],
    inst .OpMemberName [(.IdRef, [58]), (.LiteralInteger, [0]), (.LiteralString, [7173491])],
    inst .OpName [(.IdRef, [60]), (.LiteralString, [0])]]
  processed := []
  annotations := [
    inst .OpDecorate [(.IdRef, [10]), (.Decoration, [11]), (.BuiltIn, [29])],
    inst .OpDecorate [(.IdRef, [13]), (.Decoration, [6]), (.LiteralInteger, [4])],
    inst .OpMemberDecorate [(.IdRef, [14]), (.LiteralInteger, [0]), (.Decoration, [24])],
    inst .OpMemberDecorate [(.IdRef, [14]), (.LiteralInteger, [0]), (.Decoration, [35]), (.LiteralInteger, [0])],
    inst .OpDecorate [(.IdRef, [14]), (.Decoration, [2])],
    inst .OpDecorate [(.IdRef, [16]), (.Decoration, [34]), (.LiteralInteger, [0])],
    inst .OpDecorate [(.IdRef, [16]), (.Decoration, [33]), (.LiteralInteger, [0])],
    inst .OpDecorate [(.IdRef, [57]), (.Decoration, [6]), (.LiteralInteger, [4])],
    inst .OpMemberDecorate [(.IdRef, [58]), (.LiteralInteger, [0]), (.Decoration, [25])],
    inst .OpMemberDecorate [(.IdRef, [58]), (.LiteralInteger, [0]), (.Decoration, [35]), (.LiteralInteger, [0])],
    inst .OpDecorate [(.IdRef, [58]), (.Decoration, [2])],
    inst .OpDecorate [(.IdRef, [60]), (.Decoration, [34]), (.LiteralInteger, [0])],
    inst .OpDecorate [(.IdRef, [60]), (.Decoration, [33]), (.LiteralInteger, [1])]]
  globals := [
    inst .OpTypeVoid [(.IdResult, [2])],
    inst .OpTypeFunction [(.IdResult, [3]), (.IdRef, [2])],
    inst .OpTypeInt [(.IdResult, [6]), (.LiteralInteger, [32]), (.LiteralInteger, [0])],
    inst .OpTypePointer [(.IdResult, [7]), (.StorageClass, [7]), (.IdRef, [6])],
    inst .OpTypePointer [(.IdResult, [9]), (.StorageClass, [1]), (.IdRef, [6])],
    inst .OpVariable [(.IdResultType, [9]), (.IdResult, [10]), (.StorageClass, [1])],
    inst .OpTypeRuntimeArray [(.IdResult, [13]), (.IdRef, [6])],
    inst .OpTypeStruct [(.IdResult, [14]), (.IdRef, [13])],
    inst .OpTypePointer [(.IdResult, [15]), (.StorageClass, [12]), (.IdRef, [14])],
    inst .OpVariable [(.IdResultType, [15]), (.IdResult, [16]), (.StorageClass, [12])],
    inst .OpTypeInt [(.IdResult, [17]), (.LiteralInteger, [32]), (.LiteralInteger, [1])],
    inst .OpConstant [(.IdResultType, [17]), (.IdResult, [18]), (.LiteralContextDependentNumber, [0])],
    inst .OpTypePointer [(.IdResult, [20]), (.StorageClass, [12]), (.IdRef, [6])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [23]), (.LiteralContextDependentNumber, [24])],
    inst .OpTypeArray [(.IdResult, [24]), (.IdRef, [6]), (.IdRef, [23])],
    inst .OpTypePointer [(.IdResult, [25]), (.StorageClass, [4]), (.IdRef, [24])],
    inst .OpVariable [(.IdResultType, [25]), (.IdResult, [26]), (.StorageClass, [4])],
    inst .OpTypePointer [(.IdResult, [29]), (.StorageClass, [4]), (.IdRef, [6])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [31]), (.LiteralContextDependentNumber, [2])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [32]), (.LiteralContextDependentNumber, [264])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [34]), (.LiteralContextDependentNumber, [1])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [40]), (.LiteralContextDependentNumber, [8])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [52]), (.LiteralContextDependentNumber, [16])],
    inst .OpTypeRuntimeArray [(.IdResult, [57]), (.IdRef, [6])],
    inst .OpTypeStruct [(.IdResult, [58]), (.IdRef, [57])],
    inst .OpTypePointer [(.IdResult, [59]), (.StorageClass, [12]), (.IdRef, [58])],
    inst .OpVariable [(.IdResultType, [59]), (.IdResult, [60]), (.StorageClass, [12])],
    inst .OpConstant [(.IdResultType, [6]), (.IdResult, [64]), (.LiteralContextDependentNumber, [4])],
    inst .OpTypeVector [(.IdResult, [71]), (.IdRef, [6]), (.LiteralInteger, [3])],
    inst .OpConstantComposite [(.IdResultType, [71]), (.IdResult, [72]), (.IdRef, [40]), (.IdRef, [34]), (.IdRef, [34])]]
  functions := [⟨[], inst .OpFunction [(.IdResultType, [2]), (.IdResult, [4]), (.FunctionControl, [0]), (.IdRef, [3])], [], [⟨[], inst .OpLabel [(.IdResult, [5])], [
    inst .OpVariable [(.IdResultType, [7]), (.IdResult, [8]), (.StorageClass, [7])],
    inst .OpVariable [(.IdResultType, [7]), (.IdResult, [12]), (.StorageClass, [7])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [11]), (.IdRef, [10])],
    inst .OpStore [(.IdRef, [8]), (.IdRef, [11])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [19]), (.IdRef, [8])],
    inst .OpAccessChain [(.IdResultType, [20]), (.IdResult, [21]), (.IdRef, [16]), (.IdRef, [18]), (.IdRef, [19])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [22]), (.IdRef, [21])],
    inst .OpStore [(.IdRef, [12]), (.IdRef, [22])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [27]), (.IdRef, [8])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [28]), (.IdRef, [12])],
    inst .OpAccessChain [(.IdResultType, [29]), (.IdResult, [30]), (.IdRef, [26]), (.IdRef, [27])],
    inst .OpStore [(.IdRef, [30]), (.IdRef, [28])],
    inst .OpControlBarrier [(.IdScope, [31]), (.IdScope, [31]), (.IdMemorySemantics, [32])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [33]), (.IdRef, [8])],
    inst .OpBitwiseXor [(.IdResultType, [6]), (.IdResult, [35]), (.IdRef, [33]), (.IdRef, [34])],
    inst .OpAccessChain [(.IdResultType, [29]), (.IdResult, [36]), (.IdRef, [26]), (.IdRef, [35])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [37]), (.IdRef, [36])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [38]), (.IdRef, [12])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [39]), (.IdRef, [38]), (.IdRef, [37])],
    inst .OpStore [(.IdRef, [12]), (.IdRef, [39])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [41]), (.IdRef, [8])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [42]), (.IdRef, [40]), (.IdRef, [41])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [43]), (.IdRef, [12])],
    inst .OpAccessChain [(.IdResultType, [29]), (.IdResult, [44]), (.IdRef, [26]), (.IdRef, [42])],
    inst .OpStore [(.IdRef, [44]), (.IdRef, [43])],
    inst .OpControlBarrier [(.IdScope, [31]), (.IdScope, [31]), (.IdMemorySemantics, [32])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [45]), (.IdRef, [8])],
    inst .OpBitwiseXor [(.IdResultType, [6]), (.IdResult, [46]), (.IdRef, [45]), (.IdRef, [31])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [47]), (.IdRef, [40]), (.IdRef, [46])],
    inst .OpAccessChain [(.IdResultType, [29]), (.IdResult, [48]), (.IdRef, [26]), (.IdRef, [47])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [49]), (.IdRef, [48])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [50]), (.IdRef, [12])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [51]), (.IdRef, [50]), (.IdRef, [49])],
    inst .OpStore [(.IdRef, [12]), (.IdRef, [51])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [53]), (.IdRef, [8])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [54]), (.IdRef, [52]), (.IdRef, [53])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [55]), (.IdRef, [12])],
    inst .OpAccessChain [(.IdResultType, [29]), (.IdResult, [56]), (.IdRef, [26]), (.IdRef, [54])],
    inst .OpStore [(.IdRef, [56]), (.IdRef, [55])],
    inst .OpControlBarrier [(.IdScope, [31]), (.IdScope, [31]), (.IdMemorySemantics, [32])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [61]), (.IdRef, [8])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [62]), (.IdRef, [12])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [63]), (.IdRef, [8])],
    inst .OpBitwiseXor [(.IdResultType, [6]), (.IdResult, [65]), (.IdRef, [63]), (.IdRef, [64])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [66]), (.IdRef, [52]), (.IdRef, [65])],
    inst .OpAccessChain [(.IdResultType, [29]), (.IdResult, [67]), (.IdRef, [26]), (.IdRef, [66])],
    inst .OpLoad [(.IdResultType, [6]), (.IdResult, [68]), (.IdRef, [67])],
    inst .OpIAdd [(.IdResultType, [6]), (.IdResult, [69]), (.IdRef, [62]), (.IdRef, [68])],
    inst .OpAccessChain [(.IdResultType, [20]), (.IdResult, [70]), (.IdRef, [60]), (.IdRef, [18]), (.IdRef, [61])],
    inst .OpStore [(.IdRef, [70]), (.IdRef, [69])]],
    inst .OpReturn []⟩], [], inst .OpFunctionEnd []⟩]
  trailing := []

deriving instance DecidableEq for BasicBlock, Function, ModuleView

-- `view` is the module the binary holds. The operand parser recurses on a well-founded measure that the
-- kernel does not reduce, so this comparison runs compiled code at build time.
#guard (decodeWords words).toOption.bind (fun m => (validate m).toOption) = some view

/-- The shader has valid SSA form and structured control flow. -/
theorem view_checked : checkSsaAndCfg view = .ok () := by
  have h : (checkSsaAndCfg view).isOk = true := by decide +kernel
  cases hc : checkSsaAndCfg view with
  | ok u => rfl
  | error e => rw [hc] at h; cases h

/-- So the hypothesis of `checkSsaAndCfg_sound` holds of a compiled shader, and with it: -/
theorem view_valid : ∀ f ∈ view.functions, f.blocks ≠ [] →
    Cfg.StructurallyValid (Cfg.ofFunction f) ∧ SsaValid view f := (checkSsaAndCfg_sound view_checked).2

/-- **The program proved correct is the lifted binary**: its instructions, constants and local size. -/
theorem lifted : (lift view).toOption.map (fun k => (k.prog, k.consts, k.localSize)) =
    some (prog, consts, (8, 1, 1)) := by decide +kernel

#leanspv_verify_axioms view_valid
#leanspv_verify_axioms lifted

end LeanSpv.Vulkan.AllReduce
