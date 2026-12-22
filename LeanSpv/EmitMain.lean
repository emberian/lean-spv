import LeanSpv.Emit.Suite
import LeanSpv.Sbpf.Emit
import LeanSpv.Sbpf.Structured
import LeanSpv.Sbpf.Witness

/-!
# `leanspv-emit`

    leanspv-emit --sbpf-demo <out.spv>
    leanspv-emit --suite <dir>
    leanspv-emit --diff <seed> <count> [<dir>]

`--sbpf-demo` writes the divergent program of `LeanSpv.Sbpf.Witness`. `--suite` writes the sample
kernels and some sBPF programs, for SPIR-V 1.5 and 1.6. `--diff` makes random structured sBPF programs
and inputs, runs the compiled program under two schedulers of the SIMT-Step semantics (random
interleaving under `SSO`, collective steps under `CM`), and compares every record with `eval`. With a
directory it also writes, for each program, the module and the buffer before and after, for three
workgroups; `tests/vulkan_run.py` runs those on a driver.
-/

open LeanSpv LeanSpv.Core LeanSpv.Simt LeanSpv.Sbpf LeanSpv.Emit LeanSpv.Binary

namespace LeanSpv.EmitMain

/-! ## Random programs -/

/-- SplitMix64. -/
structure Rng where
  s : UInt64

abbrev Gen := StateM Rng

def next : Gen UInt64 := modifyGet fun r =>
  let s : UInt64 := r.s + 0x9E3779B97F4A7C15
  let z : UInt64 := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z : UInt64 := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

def below (n : Nat) : Gen Nat := return (← next).toNat % n

def pick {α : Type} [Inhabited α] (xs : Array α) : Gen α := return xs[← below xs.size]!

/-- Numbers at which something changes, or random ones. -/
def number : Gen (BitVec 64) := do
  match ← below 4 with
  | 0 => return BitVec.ofNat 64 (← below 40)
  | 1 => pick #[0, 1, 31, 32, 33, 63, 64, 65, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
      0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xff, 0x0123456789abcdef]
  | _ => return (← next).toBitVec

def reg : Gen SbpfReg := return ⟨(← below 11) % 11, Nat.mod_lt _ (by decide)⟩
/-- Any register but `r10`, the window pointer. -/
def dst : Gen SbpfReg := return ⟨(← below 10) % 10, by omega⟩

def src : Gen SbpfSrc := do
  if (← below 2) = 0 then return .reg (← reg) else return .imm ((← number).setWidth 32)

def aluOps : Array SbpfAluOp :=
  #[.add, .sub, .mul, .div, .mod, .or, .and, .lsh, .rsh, .arsh, .xor, .mov, .neg]
def conds : Array SbpfCond := #[.jeq, .jne, .jgt, .jge, .jlt, .jle, .jsgt, .jsge, .jslt, .jsle, .jset]

/-- Offsets are mostly aligned and in a window of `w` words, sometimes just outside or misaligned. -/
def offset (w : Nat) : Gen (BitVec 16) := do
  match ← below 8 with
  | 0 => return BitVec.ofInt 16 (-8)
  | 1 => return BitVec.ofNat 16 (8 * (← below w) + (← below 8))
  | _ => return BitVec.ofNat 16 (8 * (← below (w + 1)))

/-- Mostly the window pointer. -/
def base : Gen SbpfReg := do if (← below 8) = 0 then reg else return 10

def insn (w : Nat) : Gen SbpfInsn := do
  match ← below 10 with
  | 0 => return .be (← pick #[.be16, .be32, .be64]) (← dst)
  | 1 => return .lddw (← dst) (← number)
  | 2 | 3 => return .load64 (← dst) (← base) (← offset w)
  | 4 | 5 => return .store64 (← base) (← offset w) (← src)
  | _ =>
    let op ← pick aluOps
    let w ← pick #[SbpfWidth.w64, .w32]
    -- mostly nonzero divisors
    if op.divides && (← below 4) != 0 then
      return .alu w op (← dst) (.imm (((← number).setWidth 32) ||| 1))
    return .alu w op (← dst) (← src)

def code (w : Nat) : Gen SbpfStmt := return .code (← (List.range (← below 6)).mapM fun _ => insn w)

def stmt (w : Nat) : Nat → Gen SbpfStmt
  | 0 => code w
  | n + 1 => do
    match ← below 5 with
    | 0 => code w
    | 1 | 2 => return .seq (← stmt w n) (← stmt w n)
    | 3 => return .ite (← pick conds) (← reg) (← src) (← stmt w n) (← stmt w n)
    | _ => return .loop (← pick conds) (← reg) (← src) (← stmt w n)

def input (w : Nat) (p : SbpfCfgProg) : Gen SbpfInit := do
  let regs ← (Array.range 10).mapM fun _ => number
  let mem ← (Array.range w).mapM fun _ => number
  let status ← if (← below 16) = 0 then pure 7 else pure 0
  return { regs := fun r => if r = 10 then p.memBase else regs.getD r.val 0, mem := fun i => mem.getD i 0,
           cu := BitVec.ofNat 64 (← below 70), status }

instance : Inhabited SbpfState := ⟨{ regs := fun _ => 0, mem := fun _ => 0, cu := 0 }⟩

/-! ## Running -/

/-- The same state with the lanes tabulated, so that later steps do not walk through earlier ones. -/
def tabulate (s : State 32) : State 32 :=
  let v := Vector.ofFn s.core.threads
  { s with core := { s.core with threads := fun i => v[i] } }

def runSso (prog : Prog) : Nat → State 32 → Gen (Except String (State 32))
  | 0, _ => return .error "did not finish"
  | fuel + 1, s => do
    if let some r := s.core.ub then return .error s!"undefined behaviour: {repr r}"
    let live := (List.finRange 32).filter fun t => (s.core.threads t).running
    if live.isEmpty then return .ok s
    let t := live[(← below live.length)]?.getD 0
    -- a burst of steps of one lane
    let mut s := s
    for _ in [0:1 + (← below 40)] do
      if (s.core.threads t).running then
        match Simt.step SSO {} prog s (.lane t 0) with
        | some (s', _) => s := tabulate s'
        | none => return .error s!"lane {t} is stuck"
    runSso prog fuel s

def runCm (prog : Prog) : Nat → State 32 → Except String (State 32)
  | 0, _ => .error "did not finish"
  | fuel + 1, s =>
    if let some r := s.core.ub then .error s!"undefined behaviour: {repr r}" else
    let live := (List.finRange 32).filter fun t => (s.core.threads t).running
    if live.isEmpty then .ok s else
    let try_ (t : Fin 32) := Simt.step CM {} prog s
      (.collective t ((lanes (s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc)).map (·, 0)))
    -- local instructions are not synchronized
    match live.findSome? try_ <|> live.findSome? (fun t => Simt.step CM {} prog s (.lane t 0)) with
    | some (s', _) => runCm prog fuel (tabulate s')
    | none => .error "no group can step"

def cellsOf (s : State 32) : Cells := match s.core.mem with
  | [b] => (List.range (b.bytes.length / 8)).map fun i =>
    (initialized ((b.bytes.drop (8 * i)).take 8)).map ofLeBytes
  | _ => []

/-- The first field in which a buffer and the expected one differ. -/
def firstDiff (p : SbpfCfgProg) (got want : Cells) : Option String :=
  if got = want then none
  else (List.range want.length).findSome? fun i =>
    if got[i]? = want[i]? then none
    else some s!"workgroup {i / 32 / p.fields}, lane {i % 32}, field {i / 32 % p.fields}: {repr got[i]?} instead of {repr want[i]?}"

/-! ## Files -/

def cellBytes (c : Cells) : ByteArray := c.foldl (fun bs v =>
  (List.range 8).foldl (fun bs k => bs.push (UInt8.ofNat ((v.getD 0).toNat >>> (8 * k)))) bs) .empty

def writeModule (path : System.FilePath) : Except EmitError RawModule → IO Unit
  | .error e => throw (.userError s!"{path}: {repr e}")
  | .ok m => IO.FS.writeBinFile path (encodeBytes .little m)

def sbpfSamples : List (String × SbpfCfgProg) :=
  let r (n : Fin 11) : SbpfSrc := .reg n
  [("sbpf_divergent", divergent),
   ("sbpf_exit", { blocks := [{ label := 1, term := .exit }], memWords := 0 }),
   ("sbpf_loop", (SbpfStmt.loop .jne 1 (.imm 0) (.code [.alu .w64 .add 0 (r 1), .alu .w64 .sub 1 (.imm 1)])).toProg 0),
   ("sbpf_window", (SbpfStmt.code [.load64 0 10 0, .alu .w32 .mul 0 (.imm 7), .store64 10 8 (r 0), .be .be64 0,
     .store64 10 (-8) (r 0)]).toProg 4),
   ("sbpf_all_alu", (SbpfStmt.code (aluOps.toList.flatMap fun op =>
     [.alu .w64 op 0 (r 1), .alu .w32 op 2 (r 1), .alu .w64 op 3 (.imm 0xfffffff3)])).toProg 0),
   ("sbpf_all_cond", (conds.toList.foldr (fun c s =>
     SbpfStmt.seq (.ite c 1 (r 2) (.code [.alu .w64 .add 0 (.imm 1)]) (.code [.alu .w64 .lsh 0 (.imm 1)])) s)
     (SbpfStmt.code [])).toProg 0),
   ("sbpf_nested", (SbpfStmt.loop .jlt 0 (r 1) (.ite .jset 0 (.imm 1)
     (.loop .jslt 2 (r 3) (.code [.alu .w64 .add 2 (.imm 1)]))
     (.seq (.ite .jgt 3 (.imm 5) (.code [.alu .w64 .div 4 (r 5)]) (.code [])) (.code [.alu .w64 .add 0 (.imm 1)])))).toProg 1)]

def suite (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for s in Suite.samples do
    let versions : List (String × Version) :=
      if s.opts.version = .v1_6 then [("v16", .v1_6)] else [("v15", .v1_5), ("v16", .v1_6)]
    for (suffix, version) in versions do
      let path := dir / s!"{s.name}.{suffix}.spv"
      writeModule path (emitSimtProg s.iface s.prog { s.opts with version })
      IO.println path
  for (name, p) in sbpfSamples do
    unless p.WellFormed do throw (.userError s!"{name} is not well formed")
    for (suffix, version) in [("v15", Version.v1_5), ("v16", .v1_6)] do
      let path := dir / s!"{name}.{suffix}.spv"
      writeModule path (compileSbpfToSpv p { version })
      IO.println path

structure Tally where
  programs : Nat := 0
  blocks   : Nat := 0
  /-- Final status of each lane, by code. -/
  status   : Array Nat := .replicate 8 0
  failures : Nat := 0

def diffOne (dir? : Option System.FilePath) (name : String) (p : SbpfCfgProg) (rng : Rng) (t : Tally) :
    IO (Tally × Rng) := do
  let (inputs, rng) := (((Array.range 96).mapM fun _ => input p.memWords p) : Gen _).run rng
  let inputs' (g u : Nat) := inputs[g * 32 + u]!
  let finals := inputs.map (eval p)
  let before := pack p 3 inputs'
  let after := pack p 3 fun g u => finals[g * 32 + u]!
  -- what the lanes of workgroup 1 should leave behind
  let after₁ := pack p 3 fun g u => if g = 1 then finals[g * 32 + u]! else inputs' g u
  let prog := compileSbpfWave32 p
  let mut failures := 0
  let fail (what : String) : IO Unit := IO.eprintln s!"{name}: {what}\n{repr p}"
  unless p.WellFormed do fail "not well formed"; failures := failures + 1
  unless Cfg.checkStructuredCfg prog do fail "compiled program is not structured"; failures := failures + 1
  let start := tabulate (initState p 1 before)
  let (sso, rng) := (runSso prog 100000 start).run rng
  for (what, r) in [("SSO", sso), ("CM", runCm prog 100000 start)] do
    match r with
    | .error e => fail s!"{what}: {e}"; failures := failures + 1
    | .ok s => if let some d := firstDiff p (cellsOf s) after₁ then fail s!"{what}: {d}"; failures := failures + 1
  if let some dir := dir? then
    writeModule (dir / s!"{name}.spv") (compileSbpfToSpv p)
    IO.FS.writeBinFile (dir / s!"{name}.in") (cellBytes before)
    IO.FS.writeBinFile (dir / s!"{name}.out") (cellBytes after)
  return ({ programs := t.programs + 1, blocks := t.blocks + p.blocks.length, failures := t.failures + failures,
            status := finals.foldl (fun a s => a.modify (min 7 s.status.toNat) (· + 1)) t.status }, rng)

def diff (seed count : Nat) (dir? : Option System.FilePath) : IO UInt32 := do
  if let some dir := dir? then IO.FS.createDirAll dir
  let mut rng : Rng := ⟨.ofNat seed⟩
  let mut t : Tally := {}
  for (name, p) in sbpfSamples do
    (t, rng) ← diffOne dir? name p rng t
  for i in [0:count] do
    let ((w, s), rng') := (do let w := 1 + (← below 6); return (w, ← stmt w 3) : Gen _).run rng
    (t, rng) ← diffOne dir? s!"random_{seed}_{i}" (s.toProg w) rng' t
  IO.println s!"{t.programs} programs, {t.blocks} blocks, {t.programs * 96} lanes: {t.status[0]!} exited, {t.status[1]!} out of units, {t.status[2]!} divided by zero, {t.status[3]!} left the window, {t.status[7]!} started stopped; {t.failures} failures"
  return if t.failures = 0 then 0 else 1

def usage : String :=
  "usage: leanspv-emit --sbpf-demo <out.spv>\n       leanspv-emit --suite <dir>\n       leanspv-emit --diff <seed> <count> [<dir>]"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--sbpf-demo", out] => writeModule out (compileSbpfToSpv divergent); return 0
  | ["--suite", dir] => suite dir; return 0
  | "--diff" :: seed :: count :: rest =>
    match seed.toNat?, count.toNat?, rest with
    | some s, some c, [] => diff s c none
    | some s, some c, [dir] => diff s c (some dir)
    | _, _, _ => IO.eprintln usage; return 2
  | _ => IO.eprintln usage; return 2

end LeanSpv.EmitMain

def main (args : List String) : IO UInt32 := LeanSpv.EmitMain.main args
