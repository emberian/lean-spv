import LeanSpv.Binary.RoundTrip
import LeanSpv.Binary.Validate
import LeanSpv.Binary.Vulkan
import LeanSpv.Binary.ValidateComplete
import LeanSpv.Lift.Report
import Lean.Data.Json

/-!
# `leanspv-inspect`

    leanspv-inspect [--json] [--vulkan] [--vulkan-full] [--check-full] [--lift-summary] <file.spv>...
    leanspv-inspect --run <file.spv> <job.json>
    leanspv-inspect --lift-program <file.spv>
    leanspv-inspect --dump-grammar
    leanspv-inspect --enum-queries < queries

For each file: decode, re-encode and compare all bytes, validate, print statistics. The exit status
is 0 only if every file passes. `--vulkan` adds the requirements of the Vulkan environment.
`--vulkan-full` runs `validateVulkanComplete`, which also checks SSA dominance, structured control flow, the types of all
instructions and the interface with Vulkan.
`--check-full` adds SSA dominance, structured control flow and types,
`--lift-summary` lifts the compute entry point to a `Simt` program. `--run` executes one kernel (see
`LeanSpv.Lift.Report`) and prints the final buffers as JSON. `--lift-program` prints the lifted program, the registers
it starts with and its buffers as Lean terms, one to a line, for `scripts/embed_kernel.py`. `--json` prints one object per line. `--dump-grammar` prints the
compiled-in grammar tables as JSON, for comparison with the Khronos files, and `--enum-queries` answers `<kind> <word>` lines.
-/

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary
open Lean (Json ToJson toJson)

namespace LeanSpv.Cli

structure Report where
  bytes     : Nat
  order     : ByteOrder
  module    : RawModule
  roundTrip : Bool
  view      : Except ValidateError ModuleView
  /-- Outcome of `--vulkan`. -/
  vulkan    : Option (Except VulkanValidateError Unit) := none
  /-- Outcome of `--vulkan-full`. -/
  complete  : Option (Except ValidationError Unit) := none
  /-- Outcome of `--check-full`. -/
  full      : Option (Except String Unit) := none
  kernel    : Option (Except String LeanSpv.Lift.LiftedKernel) := none

def inspect (bs : ByteArray) : Except DecodeError Report := do
  let (order, m) ← decodeBytes bs
  return { bytes := bs.size, order, module := m, roundTrip := encodeBytes order m == bs, view := validate m }

/-- Add the checks asked for, if the module is valid so far. -/
def Report.extend (r : Report) (full lifted : Bool) : Report := match r.view with
  | .error _ => r
  | .ok v =>
    let r := if full then { r with full := some ((LeanSpv.Lift.checkFull v).map fun _ => ()) } else r
    if lifted then { r with kernel := some ((LeanSpv.Lift.lift v).mapError toString) } else r

/-- Add the Vulkan checks, if the module is valid so far. -/
def Report.withVulkan (r : Report) : Report := match r.view with
  | .error _ => r
  | .ok _ => { r with vulkan := some ((validateVulkan r.module).map fun _ => ()) }

/-- Run the complete validator, if the module is valid so far. -/
def Report.withComplete (r : Report) : Report := match r.view with
  | .error _ => r
  | .ok _ => { r with complete := some ((validateVulkanComplete r.module).map fun _ => ()) }

def Report.ok (r : Report) : Bool :=
  r.roundTrip && r.view matches .ok _ && !(r.vulkan matches some (.error _)) && !(r.complete matches some (.error _)) && !(r.full matches some (.error _)) &&
    !(r.kernel matches some (.error _))

/-- Occurrences of each opcode, most frequent first, ties by opcode. -/
def histogram (m : RawModule) : Array (UInt16 × Nat) :=
  let counts : Std.HashMap UInt16 Nat :=
    m.insts.foldl (fun h i => h.alter i.opcode fun n => some (n.getD 0 + 1)) {}
  counts.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

def opcodeName (w : UInt16) : String :=
  ((Opcode.ofWord? w).map (·.name)).getD s!"opcode {w}"

def versionString (w : UInt32) : String := s!"{(w >>> 16) &&& 0xff}.{(w >>> 8) &&& 0xff}"

def capabilityNames (v : ModuleView) : List String := v.declaredCaps.map (·.name)

/-- Execution model, function id and name of each entry point. -/
def entryPoints (v : ModuleView) : List (String × Id × String) :=
  v.entryPoints.map fun i =>
    ((((i.firstOfKind? .ExecutionModel).bind ExecutionModel.ofWord?).map (·.name)).getD "?",
      (i.firstOfKind? .IdRef).getD 0, i.string?.getD "?")

def functionJson (f : Function) : Json :=
  Json.mkObj [("id", toJson f.id.toNat), ("params", toJson (f.params.countP (·.op == .OpFunctionParameter))),
    ("blocks", toJson f.blocks.length), ("edges", toJson (f.blocks.map (·.successors.length)).sum),
    ("merges", toJson (f.blocks.countP (·.merge?.isSome)))]

def Report.json (path : String) (r : Report) : Json :=
  let base := [("file", toJson path), ("ok", toJson r.ok), ("bytes", toJson r.bytes),
    ("byteOrder", toJson (if r.order = .little then "little" else "big")),
    ("version", toJson (versionString r.module.header.version)),
    ("bound", toJson r.module.header.bound.toNat),
    ("roundTrip", toJson r.roundTrip), ("instructions", toJson r.module.insts.size),
    ("opcodes", Json.mkObj ((histogram r.module).toList.map fun (w, n) => (opcodeName w, toJson n)))] ++ match r.vulkan, r.complete with
      | some (.error e), _ => [("error", toJson (toString e))]
      | _, some (.error e) => [("error", toJson (toString e))]
      | _, _ => []
  match r.view with
  | .error e => Json.mkObj (base ++ [("error", toJson (toString e))])
  | .ok v => Json.mkObj (base ++ [("capabilities", toJson (capabilityNames v)),
      ("extensions", toJson (v.extensions.filterMap (·.string?))),
      ("extInstImports", toJson (v.extInstImports.filterMap (·.string?))),
      ("entryPoints", toJson ((entryPoints v).map fun (m, i, n) =>
        Json.mkObj [("model", toJson m), ("id", toJson i.toNat), ("name", toJson n)])),
      ("definedIds", toJson v.definedIds.length),
      ("functions", toJson (v.functions.map functionJson))] ++ (match r.full with
        | some (.error e) => [("error", toJson e)]
        | _ => []) ++ (match r.kernel with
        | some (.ok k) => [("kernel", k.json)]
        | some (.error e) => [("liftError", toJson e)]
        | none => []))

def Report.print (path : String) (r : Report) : IO Unit := do
  let h := r.module.header
  IO.println s!"{path}"
  IO.println s!"  binary        {r.bytes} bytes, {if r.order = .little then "little" else "big"}-endian, SPIR-V {versionString h.version}, generator {h.generator}, id bound {h.bound}"
  IO.println s!"  round trip    {if r.roundTrip then "all bytes identical" else "BYTES DIFFER"}"
  IO.println s!"  instructions  {r.module.insts.size}"
  let hist := histogram r.module
  let shown := (hist.toList.take 8).map fun (w, n) => s!"{opcodeName w} {n}"
  let more := if hist.size > 8 then s!", and {hist.size - 8} other opcodes" else ""
  IO.println s!"  opcodes       {", ".intercalate shown}{more}"
  match r.view with
  | .error e => IO.println s!"  INVALID       {e}"
  | .ok v =>
    IO.println s!"  capabilities  {", ".intercalate (capabilityNames v)}"
    for (model, i, name) in entryPoints v do
      IO.println s!"  entry point   {model} \"{name}\" (function {i})"
    IO.println s!"  module level  {v.annotations.length} annotations, {v.globals.length} types, constants and globals"
    let blocks := (v.functions.map (·.blocks.length)).sum
    let edges := (v.functions.flatMap (·.blocks)).map (·.successors.length) |>.sum
    let merges := (v.functions.flatMap (·.blocks)).countP (·.merge?.isSome)
    IO.println s!"  functions     {v.functions.length}, with {blocks} blocks, {edges} edges, {merges} merge instructions"
    IO.println s!"  ids           {v.definedIds.length} defined, each once"
    match r.vulkan with
    | some (.ok ()) => IO.println "  Vulkan        addressing model, memory model and workgroup size are allowed"
    | some (.error e) => IO.println s!"  INVALID       {e}"
    | none => pure ()
    match r.complete with
    | some (.ok ()) => IO.println "  Vulkan, full  SSA dominance, structured control flow, types and the interface with Vulkan are valid"
    | some (.error e) => IO.println s!"  INVALID       {e}"
    | none => pure ()
    match r.full with
    | some (.ok ()) => IO.println "  full check    SSA dominance, structured control flow and types hold"
    | some (.error e) => IO.println s!"  INVALID       {e}"
    | none => pure ()
    match r.kernel with
    | some (.ok k) =>
      let (x, y, z) := k.localSize
      IO.println s!"  kernel        {k.name}, local size {x}x{y}x{z}, {k.prog.blocks.length} blocks, {(k.prog.blocks.map (·.body.length)).sum} instructions after inlining"
      for b in k.buffers do
        IO.println s!"  buffer        {b.kind} {b.set}:{b.binding}: {b.ty}"
    | some (.error e) => IO.println s!"  NOT LIFTED    {e}"
    | none => pure ()

/-! ## Grammar dump -/

def specJson (s : OperandSpec) : Json :=
  .arr #[s.kind.name, (match s.quant with | .one => "" | .optional => "?" | .many => "*" : String), s.name]

def specsJson (ss : List OperandSpec) : Json := .arr (ss.map specJson).toArray

def grammarJson : Json :=
  let insts := Opcode.all.map fun o => Json.mkObj [("name", o.name), ("opcode", toJson o.toWord.toNat),
    ("aliases", toJson o.aliases), ("class", toString (repr o.instClass)),
    ("resultType", o.hasResultType), ("resultId", o.hasResultId), ("operands", specsJson o.operands),
    ("capabilities", toJson (o.capabilities.map (·.name))), ("extensions", toJson o.extensions),
    ("version", toJson (o.sinceVersion.map fun (a, b) => s!"{a}.{b}"))]
  let glsl := GlslStd450Op.all.map fun o => Json.mkObj [("name", o.name),
    ("opcode", toJson o.toWord.toNat), ("operands", specsJson o.operands)]
  Json.mkObj [("instructions", .arr insts.toArray), ("glsl", .arr glsl.toArray),
    ("capabilityClosure", Json.mkObj (Capability.all.map fun c =>
      (c.name, toJson ((Capability.closure [c]).map (·.name)))))]

/-- Read `<kind> <word>` lines; answer each with the parameters and the capability requirements of
that enumerant or mask, or with `null`. -/
partial def answerEnumQueries (input : IO.FS.Stream) (kinds : Std.HashMap String OperandKind) :
    IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let answer := match (line.trimAscii.toString.splitOn " ") with
    | [k, w] => (kinds[k]?.bind fun k => w.toNat?.bind fun w =>
        (k.enumParams? (.ofNat w)).map fun ps => Json.mkObj [("params", specsJson ps),
          ("capabilities", toJson ((OperandKind.enumCaps k (.ofNat w)).map fun (cs : List Capability) => cs.map Capability.name))]).getD Json.null
    | _ => Json.null
  IO.println answer.compress
  answerEnumQueries input kinds

/-! ## Entry point -/

def usage : String :=
  "usage: leanspv-inspect [--json] [--vulkan] [--vulkan-full] [--check-full] [--lift-summary] <file.spv>...\n       leanspv-inspect --run <file.spv> <job.json>\n       leanspv-inspect --lift-program <file.spv>\n       leanspv-inspect --dump-grammar\n       leanspv-inspect --enum-queries < queries"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--dump-grammar"] => IO.println grammarJson.compress; return 0
  | ["--enum-queries"] =>
    answerEnumQueries (← IO.getStdin) (.ofList (OperandKind.all.map fun k => (k.name, k)))
    return 0
  | ["--lift-program", path] =>
    let bytes ← IO.FS.readBinFile path
    let result : Except String LeanSpv.Lift.LiftedKernel := do
      let r ← (inspect bytes).mapError toString
      let v ← r.view.mapError toString
      (LeanSpv.Lift.lift v).mapError toString
    match result with
    | .error e => IO.eprintln e; return 1
    | .ok k =>
      let line {α : Type} [Repr α] (a : α) : IO Unit := IO.println ((repr a).pretty 10000000)
      for b in k.prog.blocks do line b
      IO.println ""
      line k.consts
      line (k.builtIns.map fun r => (r.reg, r.var, r.comp))
      line k.localSize
      line (k.buffers.map fun b => (b.sc, b.index, b.set, b.binding))
      return 0
  | ["--run", path, job] =>
    let bytes ← IO.FS.readBinFile path
    let job ← IO.FS.readFile job
    let result : Except String Json := do
      let r ← (inspect bytes).mapError toString
      let v ← r.view.mapError toString
      LeanSpv.Lift.runJob v (← Json.parse job)
    match result with
    | .ok j => IO.println j.compress; return 0
    | .error e => IO.println (Json.mkObj [("error", toJson e)]).compress; return 1
  | _ =>
    let json := args.contains "--json"
    let vulkan := args.contains "--vulkan"
    let complete := args.contains "--vulkan-full"
    let full := args.contains "--check-full"
    let lifted := args.contains "--lift-summary"
    let files := args.filter (!["--json", "--vulkan", "--vulkan-full", "--check-full", "--lift-summary"].contains ·)
    if files.isEmpty || files.any (·.startsWith "--") then
      IO.eprintln usage
      return 2
    let mut ok := true
    for path in files do
      let bs ← try IO.FS.readBinFile path catch e =>
        IO.eprintln s!"{path}: {e}"
        ok := false
        continue
      match inspect bs with
      | .error e =>
        ok := false
        if json then
          IO.println (Json.mkObj [("file", toJson path), ("ok", toJson false),
            ("error", toJson (toString e))]).compress
        else IO.println s!"{path}\n  REFUSED       {e}"
      | .ok r =>
        let r := if vulkan then r.withVulkan else r
        let r := if complete then r.withComplete else r
        let r := r.extend full lifted
        ok := ok && r.ok
        if json then IO.println (r.json path).compress else r.print path
    return if ok then 0 else 1

end LeanSpv.Cli

def main (args : List String) : IO UInt32 := LeanSpv.Cli.main args
