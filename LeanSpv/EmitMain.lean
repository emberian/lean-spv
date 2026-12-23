import LeanSpv.Emit.Suite
import LeanSpv.Sbpf.Emit
import LeanSpv.Sbpf.Structured
import LeanSpv.Sbpf.Witness
import LeanSpv.Sbpf.FlatBinary

/-!
# `leanspv-emit`

    leanspv-emit --sbpf-demo <out.spv>
    leanspv-emit --suite <dir>
    leanspv-emit --diff <seed> <count> [<dir>]
    leanspv-emit --flat <seed> <count> [<dir>]
    leanspv-emit --compile <seed> <count> [<dir>]

`--sbpf-demo` writes the divergent program of `LeanSpv.Sbpf.Witness`. `--suite` writes the sample
kernels and some sBPF programs, for SPIR-V 1.5 and 1.6. `--diff` makes random structured sBPF programs
and inputs, runs the compiled program under two schedulers of the SIMT-Step semantics (random
interleaving under `SSO`, collective steps under `CM`), and compares every record with `eval`. With a
directory it also writes, for each program, the module and the buffer before and after, for three
workgroups; `tests/vulkan_run.py` runs those on a driver. `--flat` does the same for flat programs, whose random
jumps and calls make loops with several entries and code that is never reached, and also compares the structured program with
the flat one; seed 0 runs the named samples. `--compile` only compiles: it is not proved that the compiler accepts every
program that fits, so this looks for one that it refuses.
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

def reg : Gen SbpfReg := return ⟨(← below 11) % 11, by omega⟩
/-- Any register but `r10`, the window pointer. -/
def dst : Gen SbpfReg := return ⟨(← below 10) % 10, by omega⟩

def src : Gen SbpfSrc := do
  if (← below 2) = 0 then return .reg (← reg) else return .imm ((← number).setWidth 32)

def aluOps : Array SbpfAluOp :=
  #[.add, .sub, .mul, .div, .mod, .or, .and, .lsh, .rsh, .arsh, .xor, .mov, .neg]
def conds : Array SbpfCond := #[.jeq, .jne, .jgt, .jge, .jlt, .jle, .jsgt, .jsge, .jslt, .jsle, .jset]

def size : Gen SbpfSize := pick #[.u8, .u16, .u32, .u64]

/-- Offsets are mostly aligned and in a window of `w` words, sometimes just outside or misaligned. -/
def offset (w : Nat) (z : SbpfSize) : Gen (BitVec 16) := do
  match ← below 10 with
  | 0 => return BitVec.ofInt 16 (-8)
  | 1 | 2 => return BitVec.ofNat 16 (8 * (← below w) + (← below 8))
  | 3 => return BitVec.ofNat 16 (8 * w)
  | _ => return BitVec.ofNat 16 (z.bytes * (← below (8 * w / z.bytes)))

/-- Mostly the window pointer. -/
def base : Gen SbpfReg := do if (← below 8) = 0 then reg else return 10

def insn (w : Nat) : Gen SbpfInsn := do
  match ← below 10 with
  | 0 => return .be (← pick #[.be16, .be32, .be64]) (← dst)
  | 1 => return .lddw (← dst) (← number)
  | 2 | 3 => let z ← size; return .load z (← dst) (← base) (← offset w z)
  | 4 | 5 => let z ← size; return .store z (← base) (← offset w z) (← src)
  | _ =>
    let op ← pick aluOps
    let w ← pick #[SbpfWidth.w64, .w32]
    -- mostly nonzero divisors
    if op.divides && (← below 4) != 0 then
      return .alu w op (← dst) (.imm (((← number).setWidth 32) ||| 1))
    return .alu w op (← dst) (← src)

def code (w : Nat) : Gen SbpfStmt := return .code (← (List.range (← below 6)).mapM fun _ => insn w)

def guard : Gen SbpfGuard := do
  return { cond := (← pick conds), dst := (← reg), src := (← src), taken := (← below 2) = 0 }

def stmt (w : Nat) : Nat → Gen SbpfStmt
  | 0 => code w
  | n + 1 => do
    match ← below 5 with
    | 0 => code w
    | 1 | 2 => return .seq (← stmt w n) (← stmt w n)
    | 3 => return .ite (← guard) (← stmt w n) (← stmt w n)
    | _ => if (← below 2) = 0 then return .loop (← guard) (← stmt w n) else return .doWhile (← stmt w n) (← guard)

/-- A flat program of `n + 1` instructions whose jumps and calls go anywhere. -/
def flat (w n : Nat) : Gen FlatSbpfProg := do
  let code ← (Array.range n).mapM fun _ => do
    match ← below 13 with
    | 0 => return FlatInsn.ja (← below (n + 1))
    | 12 => return .call (← below (n + 1))
    | 1 | 2 | 3 | 5 | 6 => return .jcc (← pick conds) (← reg) (← src) (← below (n + 1))
    | 4 => if (← below 8) = 0 then return .exit else return .insn (← insn w)
    | _ => return .insn (← insn w)
  return { code := code.push .exit, memWords := w, maxCalls := ← below 3, frameSize := ← pick #[0, 8, 0xfffffff8, 0x1000] }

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

/-- Drop bindings that later ones hide, which no lookup sees. Loops would otherwise make the lists long. -/
def compact (s : State 32) : State 32 :=
  let v := Vector.ofFn fun i =>
    let th := s.core.threads i
    let (kept, _) := th.regs.foldl (init := (#[], ({} : Std.HashSet Id))) fun (kept, seen) x =>
      if seen.contains x.1 then (kept, seen) else (kept.push x, seen.insert x.1)
    { th with regs := kept.toList }
  { s with core := { s.core with threads := fun i => v[i] } }

def runSso (prog : Prog) : Nat → State 32 → Gen (Except String (State 32))
  | 0, _ => return .error "did not finish"
  | fuel + 1, s => do
    if let some r := s.core.ub then return .error s!"undefined behaviour: {repr r}"
    let live := (List.finRange 32).filter fun t => (s.core.threads t).running
    if live.isEmpty then return .ok s
    let t := live[(← below live.length)]?.getD 0
    -- a burst of steps of one lane
    let mut s := if fuel % 64 = 0 then compact s else s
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
    | some (s', _) => runCm prog fuel (if fuel % 128 = 0 then compact s' else tabulate s')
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
  let r (n : SbpfReg) : SbpfSrc := .reg n
  [("sbpf_divergent", divergent),
   ("sbpf_exit", { blocks := [{ label := 1, term := .exit }], memWords := 0 }),
   ("sbpf_loop", (SbpfStmt.loop { cond := .jne, dst := 1, src := .imm 0 } (.code [.alu .w64 .add 0 (r 1), .alu .w64 .sub 1 (.imm 1)])).toProg 0),
   ("sbpf_window", (SbpfStmt.code [.load .u64 0 10 0, .alu .w32 .mul 0 (.imm 7), .store .u64 10 8 (r 0), .be .be64 0,
     .store .u64 10 (-8) (r 0)]).toProg 4),
   ("sbpf_sizes", (SbpfStmt.code [.load .u8 0 10 3, .load .u16 2 10 5, .load .u32 3 10 1, .load .u64 4 10 8, .store .u8 10 23 (r 1),
     .store .u16 10 16 (r 1), .store .u32 10 18 (.imm 0xfedcba98), .store .u64 10 24 (.imm 0xfedcba98), .store .u16 10 31 (r 1)]).toProg 4),
   ("sbpf_all_alu", (SbpfStmt.code (aluOps.toList.flatMap fun op =>
     [.alu .w64 op 0 (r 1), .alu .w32 op 2 (r 1), .alu .w64 op 3 (.imm 0xfffffff3)])).toProg 0),
   ("sbpf_all_cond", (conds.toList.foldr (fun c s =>
     SbpfStmt.seq (.ite { cond := c, dst := 1, src := r 2 } (.code [.alu .w64 .add 0 (.imm 1)]) (.code [.alu .w64 .lsh 0 (.imm 1)])) s)
     (SbpfStmt.code [])).toProg 0),
   ("sbpf_nested", (SbpfStmt.loop { cond := .jlt, dst := 0, src := r 1 } (.ite { cond := .jset, dst := 0, src := .imm 1 }
     (.loop { cond := .jslt, dst := 2, src := r 3 } (.code [.alu .w64 .add 2 (.imm 1)]))
     (.seq (.ite { cond := .jgt, dst := 3, src := .imm 5 } (.code [.alu .w64 .div 4 (r 5)]) (.code [])) (.code [.alu .w64 .add 0 (.imm 1)])))).toProg 1)]

/-- Flat programs, and whether they need a dispatch loop. -/
def flatSamples : List (String × FlatSbpfProg × Bool) :=
  let r (n : SbpfReg) : SbpfSrc := .reg n
  let add (d : SbpfReg) (v : BitVec 32) : FlatInsn := .insn (.alu .w64 .add d (.imm v))
  let prog (code : List FlatInsn) : FlatSbpfProg := { code := code.toArray, memWords := 4 }
  [("flat_straight", prog [add 0 1, .ja 3, add 0 100, .insn (.store .u64 10 8 (r 0)), .exit], false),
   -- if r1 > 11 { r0 += 1 } else { r0 += 2 }; r0 *= 3
   ("flat_if_else", prog [.jcc .jgt 1 (.imm 11) 3, add 0 2, .ja 4, add 0 1, .insn (.alu .w64 .mul 0 (.imm 3)), .exit], false),
   -- while r1 != 0 { r0 += r1; r1 -= 1 }
   ("flat_while", prog [.insn (.alu .w64 .and 1 (.imm 7)), .jcc .jeq 1 (.imm 0) 5, .insn (.alu .w64 .add 0 (r 1)),
     .insn (.alu .w64 .sub 1 (.imm 1)), .ja 1, .exit], false),
   -- do { r0 += r1; r1 -= 1 } while r1 > 3, as compilers emit it
   ("flat_do_while", prog [.insn (.alu .w64 .and 1 (.imm 7)), .insn (.alu .w64 .add 0 (r 1)), .insn (.alu .w64 .sub 1 (.imm 1)),
     .jcc .jsgt 1 (.imm 3) 1, .exit], false),
   -- an error path that leaves early
   ("flat_early_exit", prog [.jcc .jeq 1 (.imm 5) 5, .insn (.load .u64 0 10 0), .insn (.alu .w64 .div 0 (r 2)),
     .insn (.store .u64 10 8 (r 0)), .exit, .insn (.alu .w64 .mov 0 (.imm 99)), .exit], false),
   -- if (a && b) { … }, inside a loop
   ("flat_nested", prog [.insn (.alu .w64 .and 1 (.imm 15)), .jcc .jeq 1 (.imm 0) 8, .jcc .jset 1 (.imm 1) 6, .jcc .jgt 1 (.imm 9) 6,
     add 0 5, add 2 1, .insn (.alu .w64 .sub 1 (.imm 1)), .ja 1, .exit], false),
   -- a loop between 2 and 4 that is entered at both
   ("flat_two_entries", prog [.insn (.alu .w64 .and 1 (.imm 15)), .jcc .jgt 2 (.imm 7) 4, add 0 1, .insn (.alu .w64 .xor 3 (r 0)),
     add 0 3, .insn (.alu .w64 .sub 1 (.imm 1)), .jcc .jsgt 1 (.imm 0) 2, .exit], true),
   -- jumps across each other
   ("flat_cross", prog [.jcc .jgt 1 (.imm 3) 4, add 0 1, .jcc .jgt 2 (.imm 3) 5, .ja 7, add 0 2, add 0 4, .jcc .jgt 0 (.imm 90) 1,
     add 0 8, .exit], true),
   -- never ends but by running out of units
   ("flat_spin", prog [add 0 1, .ja 0], true),
   -- a loop that is left in two ways
   ("flat_break", prog [.insn (.alu .w64 .and 1 (.imm 15)), .jcc .jeq 1 (.imm 0) 6, .insn (.alu .w64 .sub 1 (.imm 1)),
     .jcc .jeq 1 (r 2) 6, add 0 1, .ja 1, .exit], true),
   -- reverse 16 bytes into the next 16
   ("flat_bytes", prog [.insn (.alu .w64 .mov 1 (.imm 0)), .insn (.alu .w64 .mov 2 (r 10)), .insn (.alu .w64 .add 2 (r 1)),
     .insn (.load .u8 3 2 0), .insn (.alu .w64 .mov 2 (r 10)), .insn (.alu .w64 .sub 2 (r 1)), .insn (.store .u8 2 31 (r 3)),
     add 1 1, .jcc .jlt 1 (.imm 16) 1, .exit], false),
   -- an access at any of 32 offsets, which faults if it crosses into the next word
   ("flat_unaligned", prog [.insn (.alu .w64 .and 1 (.imm 31)), .insn (.alu .w64 .add 1 (r 10)), .insn (.load .u16 2 1 0),
     .insn (.store .u32 1 0 (r 2)), .insn (.load .u64 3 1 0), .exit], false),
   -- a function that uses the registers and the frame of its own
   ("flat_call", { prog [.insn (.alu .w64 .mov 6 (r 1)), .insn (.store .u32 10 4 (.imm 7)), .call 6, .insn (.load .u32 2 10 4),
     .insn (.alu .w64 .add 0 (r 6)), .exit, .insn (.alu .w64 .mov 6 (.imm 5)), .insn (.store .u32 10 4 (r 1)), .insn (.load .u64 0 10 0),
     .insn (.alu .w64 .mul 0 (r 6)), .exit] with frameSize := 16 }, false),
   -- two functions, each called twice, one from inside a loop
   ("flat_calls", prog [.insn (.alu .w64 .and 1 (.imm 3)), .insn (.alu .w64 .mov 7 (r 1)), .call 8, .insn (.alu .w64 .sub 7 (.imm 1)),
     .jcc .jsgt 7 (.imm 0) 2, .call 11, .insn (.alu .w64 .add 0 (r 7)), .exit,
     .insn (.alu .w64 .mov 7 (.imm 9)), .call 11, .exit,
     .jcc .jset 0 (.imm 1) 13, add 0 3, .insn (.alu .w64 .mul 0 (.imm 5)), .exit], false),
   -- the factorial of r1, which may be too deep
   ("flat_recursion", { prog [.insn (.alu .w64 .and 1 (.imm 7)), .call 3, .exit, .jcc .jne 1 (.imm 0) 6, .insn (.alu .w64 .mov 0 (.imm 1)), .exit,
     .insn (.alu .w64 .mov 6 (r 1)), .insn (.alu .w64 .sub 1 (.imm 1)), .call 3, .insn (.alu .w64 .mul 0 (r 6)), .exit] with maxCalls := 6 }, false)]

def dispatches (p : FlatSbpfProg) : Bool := match structurize p.inline with
  | .seq (.code [.lddw 11 _] 0) _ => true
  | _ => false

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
  for (name, p, _) in flatSamples do
    for (suffix, version) in [("v15", Version.v1_5), ("v16", .v1_6)] do
      let path := dir / s!"{name}.{suffix}.spv"
      writeModule path (compileSbpfToSpv p.structured { version })
      IO.println path

structure Tally where
  programs : Nat := 0
  blocks   : Nat := 0
  /-- Final status of each lane, by code. -/
  status   : Array Nat := .replicate 8 0
  /-- Flat programs that need a dispatch loop. -/
  dispatched : Nat := 0
  failures : Nat := 0

/-- Do a flat run and a structured run agree, as `inline_refines` and `structurize_refines` say? -/
def agrees (w : Nat) (a b : SbpfState) : Bool :=
  a.status = b.status && (a.status = Status.outOfCu || (a.cu = b.cu && (List.finRange 11).all (fun r => a.regs r.castSucc = b.regs r.castSucc) &&
    (List.range w).all fun i => a.mem i = b.mem i))

def diffOne (dir? : Option System.FilePath) (name : String) (p : SbpfCfgProg) (rng : Rng) (t : Tally)
    (spec : Option FlatSbpfProg := none) : IO (Tally × Rng) := do
  let (inputs, rng) := (((Array.range 96).mapM fun _ => input (p.memWords + p.spillWords) p) : Gen _).run rng
  let inputs' (g u : Nat) := inputs[g * 32 + u]!
  let finals := inputs.map (eval p)
  let before := pack p 3 inputs'
  let after := pack p 3 fun g u => finals[g * 32 + u]!
  -- what the lanes of workgroup 1 should leave behind, in a buffer for two
  let after₁ := pack p 2 fun g u => if g = 1 then finals[g * 32 + u]! else inputs' g u
  let prog := compileSbpfWave32 p
  let mut failures := 0
  let fail (what : String) : IO Unit := IO.eprintln s!"{name}: {what}\n{repr p}"
  if let some q := spec then
    for i in inputs, f in finals do
      unless agrees q.memWords (q.eval i) f do fail "the structured program does something else"; failures := failures + 1
  unless p.WellFormed do fail "not well formed"; failures := failures + 1
  unless Cfg.checkStructuredCfgFast prog do fail "compiled program is not structured"; failures := failures + 1
  let start := tabulate (initState p 1 (pack p 2 inputs'))
  let (sso, rng) := (runSso prog 100000 start).run rng
  for (what, r) in [("SSO", sso), ("CM", runCm prog 100000 start)] do
    match r with
    | .error e => fail s!"{what}: {e}"; failures := failures + 1
    | .ok s => if let some d := firstDiff p (cellsOf s) after₁ then fail s!"{what}: {d}"; failures := failures + 1
  if let some dir := dir? then
    writeModule (dir / s!"{name}.spv") (compileSbpfToSpv p)
    IO.FS.writeBinFile (dir / s!"{name}.in") (cellBytes before)
    IO.FS.writeBinFile (dir / s!"{name}.out") (cellBytes after)
  let status := finals.foldl (fun a s => a.modify (min 7 s.status.toNat) (· + 1)) t.status
  return ({ t with programs := t.programs + 1, blocks := t.blocks + p.blocks.length, failures := t.failures + failures, status }, rng)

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

def flatDiff (seed count : Nat) (dir? : Option System.FilePath) : IO UInt32 := do
  if let some dir := dir? then IO.FS.createDirAll dir
  let mut rng : Rng := ⟨.ofNat (seed + 1000)⟩
  let mut t : Tally := {}
  for (name, p, d) in if seed = 0 then flatSamples else [] do
    unless p.Verified && p.Fits do
      IO.eprintln s!"{name}: not verified, or too large"
      t := { t with failures := t.failures + 1 }
    (t, rng) ← diffOne dir? name p.structured rng t p
    unless dispatches p = d do
      IO.eprintln s!"{name}: dispatched is {dispatches p}, not {d}"
      t := { t with failures := t.failures + 1 }
  for i in [0:count] do
    let (p, rng') := (do flat (1 + (← below 4)) (6 + (← below 20)) : Gen _).run rng
    if dispatches p then t := { t with dispatched := t.dispatched + 1 }
    (t, rng) ← diffOne dir? s!"flat_{seed}_{i}" p.structured rng' t p
  IO.println s!"{t.programs} flat programs, {t.dispatched} of {count} random ones dispatched, {t.blocks} blocks, {t.programs * 96} lanes: {t.status[0]!} exited, {t.status[1]!} out of units, {t.status[2]!} divided by zero, {t.status[3]!} left the window, {t.status[4]!} called too deep; {t.failures} failures"
  return if t.failures = 0 then 0 else 1

/-- Compile many random flat programs, without running them. -/
def compileOnly (seed count : Nat) (dir? : Option System.FilePath) : IO UInt32 := do
  if let some dir := dir? then IO.FS.createDirAll dir
  let mut rng : Rng := ⟨.ofNat (seed + 2000)⟩
  let mut (dispatched, large, refused, insns) := (0, 0, 0, 0)
  for i in [0:count] do
    let (p, rng') := (do flat (1 + (← below 9)) (1 + (← below 24)) : Gen _).run rng
    rng := rng'
    -- as many open calls as leave the program at a moderate size
    let p := (([3, 2, 1].map fun c => { p with maxCalls := c }).find? fun p => p.insts.size * p.code.size ≤ 72).getD { p with maxCalls := 0 }
    insns := insns + p.inline.code.size
    if dispatches p then dispatched := dispatched + 1
    match compileFlatSbpfBytes p with
    | .ok bs => if let some dir := dir? then IO.FS.writeBinFile (dir / s!"compile_{seed}_{i}.spv") bs
    | .error .tooLarge => large := large + 1
    | .error e =>
      refused := refused + 1
      IO.eprintln s!"compile_{seed}_{i}: {repr e}\n{repr p}"
  IO.println s!"{count} flat programs compiled, {insns} instructions with calls inlined, {dispatched} dispatched, {large} too large, {refused} refused"
  return if refused = 0 then 0 else 1

def usage : String :=
  "usage: leanspv-emit --sbpf-demo <out.spv>\n       leanspv-emit --suite <dir>\n       leanspv-emit --diff <seed> <count> [<dir>]\n       leanspv-emit --flat <seed> <count> [<dir>]\n       leanspv-emit --compile <seed> <count> [<dir>]"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--sbpf-demo", out] => writeModule out (compileSbpfToSpv divergent); return 0
  | ["--suite", dir] => suite dir; return 0
  | mode :: seed :: count :: rest =>
    let run := match mode with
      | "--diff" => some diff
      | "--flat" => some flatDiff
      | "--compile" => some compileOnly
      | _ => none
    match run, seed.toNat?, count.toNat?, rest with
    | some run, some s, some c, [] => run s c none
    | some run, some s, some c, [dir] => run s c (some dir)
    | _, _, _, _ => IO.eprintln usage; return 2
  | _ => IO.eprintln usage; return 2

end LeanSpv.EmitMain

def main (args : List String) : IO UInt32 := LeanSpv.EmitMain.main args
