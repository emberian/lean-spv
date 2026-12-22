import LeanSpv.Lift.Run
import Lean.Data.Json

/-!
# Reports of the lifter for `leanspv-inspect` (`LeanSpv.Lift.Report`)

`--check-full` runs `checkSsaAndCfg` and `checkTypes`; `--lift-summary` lifts and describes the kernel;
`--run` executes it on a job given as JSON:

    {"groups": [1, 1, 1], "subgroupSize": 32, "push": "<hex>",
     "buffers": {"0": "<hex>", ...}, "spec": {"0": 7}, "entry": "main"}

Buffer keys are `binding` or `set:binding`. The answer has the final bytes of every buffer.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Binary LeanSpv.Simt
open Lean (Json toJson)

/-- Everything there is to check about a validated module. -/
def checkFull (v : ModuleView) : Except String ModuleTable := do
  (checkSsaAndCfg v).mapError toString
  let t ← (ModuleTable.build v).mapError toString
  (checkTypes t v).mapError toString
  return t

def BufferDesc.kind (b : BufferDesc) : String := match b.sc with
  | .workgroup => "workgroup"
  | .pushConstant => "push constant"
  | .uniform => "uniform"
  | _ => "storage"

def LiftedKernel.json (k : LiftedKernel) : Json :=
  let (x, y, z) := k.localSize
  Json.mkObj [("entry", toJson k.name), ("localSize", toJson [x, y, z]),
    ("blocks", toJson k.prog.blocks.length), ("instructions", toJson (k.prog.blocks.map (·.body.length)).sum),
    ("constants", toJson k.consts.length),
    ("builtIns", toJson ((k.builtIns.map fun b => (repr b.var).pretty.splitOn "." |>.getLast!).eraseDups)),
    ("vulkanMemoryModel", toJson k.vulkanMemory),
    ("buffers", .arr (k.buffers.map fun b => Json.mkObj [("kind", toJson b.kind), ("set", toJson b.set),
      ("binding", toJson b.binding), ("cellBytes", toJson b.cell.bytes), ("type", toJson (toString b.ty))]).toArray)]

/-! ## Jobs -/

def hexDigit? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8 else none

def parseHex (s : String) : Except String ByteArray :=
  let rec go : List Char → ByteArray → Except String ByteArray
    | [], acc => .ok acc
    | a :: b :: r, acc => match hexDigit? a, hexDigit? b with
      | some a, some b => go r (acc.push (a * 16 + b))
      | _, _ => .error "bad hex digit"
    | [_], _ => .error "odd number of hex digits"
  go s.toList .empty

def digits : Array Char := "0123456789abcdef".toList.toArray

def cellsHex (ty : ElemTy) (cells : List (Option (BitVec 64))) : String :=
  let push (s : String) (w : BitVec 64) : String := (List.range ty.bytes).foldl (fun s j =>
    let b := (w >>> (8 * j)).toNat % 256
    (s.push digits[b / 16]!).push digits[b % 16]!) s
  cells.foldl (fun s c => match c with | some w => push s w | none => s ++ "".pushn '?' (2 * ty.bytes)) ""

def runJob (v : ModuleView) (job : Json) : Except String Json := do
  let nat3 (j : Json) : Except String (Nat × Nat × Nat) := do
    match ← (← j.getArr?).toList.mapM (·.getNat?) with
    | [x, y, z] => return (x, y, z)
    | _ => .error "groups must have three entries"
  let sh : Shape :=
    { groups := ← match job.getObjVal? "groups" with | .ok j => nat3 j | .error _ => pure (1, 1, 1)
      sgSize := ← match job.getObjVal? "subgroupSize" with | .ok j => j.getNat? | .error _ => pure 32 }
  let push ← match job.getObjVal? "push" with | .ok j => (do parseHex (← j.getStr?)) | .error _ => pure .empty
  let fields (key : String) : Except String (List (String × Json)) := match job.getObjVal? key with
    | .ok j => (·.toList) <$> j.getObj?
    | .error _ => .ok []
  let bufs ← (← fields "buffers").mapM fun (k, j) => do
    let index ← match (k.splitOn ":").map (·.toNat?) with
      | [some b] => pure (descriptorIndex 0 b)
      | [some s, some b] => pure (descriptorIndex s b)
      | _ => .error s!"bad buffer key {k}"
    return (index, k, ← parseHex (← j.getStr?))
  let spec ← (← fields "spec").mapM fun (k, j) => do
    match k.toNat? with
    | some i => return (i, UInt64.ofNat (← j.getNat?))
    | none => .error s!"bad SpecId {k}"
  let entry? := (job.getObjVal? "entry").toOption.bind (·.getStr?.toOption)
  let k ← (lift v spec entry?).mapError toString
  let mem ← (k.memory (bufs.map fun (i, _, b) => (i, b)) push).mapError toString
  let (out, steps) ← (k.run sh mem).mapError toString
  let buffers := bufs.filterMap fun (i, key, _) =>
    (out.find? fun b => b.binding == i && b.sc != .pushConstant).map fun b => (key, toJson (cellsHex b.ty b.cells))
  return Json.mkObj [("steps", toJson steps), ("buffers", Json.mkObj buffers)]

end LeanSpv.Lift
