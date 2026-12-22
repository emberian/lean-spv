import LeanSpv.Sbpf.Region

/-!
# Structured control flow for any flat program (`LeanSpv.Sbpf.Structurize`)

`structurize p` is a statement that does what the flat program `p` does, for every `p`: with jumps forward, backward and
across, and loops with several entries (`structurize_refines`).

**Regions.** `region` follows the code from an index and builds straight code, conditionals and loops as it recognizes
them. It stops where a structured statement cannot go on: at an index that jumps from elsewhere also reach. If the
region from index 0 ends only at the end of the program, it is the result, and nothing is dispatched.

**Dispatch.** Otherwise the regions become the cases of a loop. Each ends by putting the index at which the program goes
on into `r11`, and the loop finds the case of that index by a balanced tree of comparisons. If the regions do not fit
together, every index becomes a case.

What `region` recognizes is a matter of heuristics, with no influence on correctness: each step of it is an instance of
a lemma of `LeanSpv.Sbpf.Region`.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

variable (p : FlatSbpfProg)

/-! ## Reading code -/

/-- Instructions from `pc` on, their cost and the index after them: up to a conditional jump, an instruction that may
fault, or an index in `joint`. -/
def chunk (joint : Nat → Bool) : Nat → Nat → List SbpfInsn × Nat × Nat
  | 0, pc => ([], 0, pc)
  | f + 1, pc => match p.code[pc]? with
    | some (.insn i) =>
      if i.faults || joint (pc + 1) then ([i], 1, pc + 1)
      else
        let r := chunk joint f (pc + 1)
        (i :: r.1, r.2.1 + 1, r.2.2)
    | some (.ja t) =>
      if joint t then ([], 1, t)
      else
        let r := chunk joint f t
        (r.1, r.2.1 + 1, r.2.2)
    | some .exit => ([], 1, p.code.size)
    | _ => ([], 0, pc)

/-- A guard at `pc`, with the indices it leads to if it holds and if not. Its jump is not at a joint, unless that is
`pc` itself. -/
def guardAt (joint : Nat → Bool) (f pc : Nat) : Option (SbpfGuard × Nat × Nat) :=
  let r := chunk p joint f pc
  match p.code[r.2.2]? with
  | some (.jcc c d src t) =>
    if (r.2.1 = 0 || !joint r.2.2) && r.1.all fun i => !i.faults then some ({ pre := r.1, cond := c, dst := d, src, cost := r.2.1 + 1 }, t, r.2.2 + 1)
    else none
  | _ => none

/-! ## Regions -/

/-- Where a region ends: always at one index, or at one of several, which is then in `r11`. -/
inductive Exit where
  | one (m : Nat)
  | many (L : List Nat)
  deriving DecidableEq, Repr, Inhabited

def Exit.ending : Exit → Ending
  | .one m => At m
  | .many L => Dyn L

/-- A statement (`none` does nothing), where it ends, and how many jumps arrive there. -/
structure Region where
  stmt : Option SbpfStmt
  out  : Exit
  cnt  : Nat
  deriving Repr, Inhabited

def Region.code (r : Region) : SbpfStmt := r.stmt.getD (.code [] 0)

/-- Every index beyond the program is its end. -/
def cap (m : Nat) : Nat := if m < p.code.size then m else p.code.size

/-- The region with its last index in `r11`. -/
def Region.dyn (r : Region) : SbpfStmt × List Nat := match r.out, r.stmt with
  | .one m, none => (setPc (cap p m), [cap p m])
  | .one m, some s => (.seq s (setPc (cap p m)), [cap p m])
  | .many L, _ => (r.code, L)

/-- First `s`, then the region. -/
def Region.after (s : SbpfStmt) (r : Region) : Region := match r.stmt with
  | none => { r with stmt := some s }
  | some t => { r with stmt := some (.seq s t) }

/-- What `region` is called with. -/
structure Task where
  /-- Headers of the loops around. -/
  stops : List Nat := []
  /-- Stop before a guard that leads here. -/
  tail  : Option Nat := none
  /-- 0: go on from another region; 1: start at an index that must be entered; 2: enter the body of a loop. -/
  enter : Nat := 0
  pc    : Nat
  /-- Jumps that arrive. -/
  cnt   : Nat := 1

section
/- `indeg` counts the jumps to an index, and `rec` builds smaller regions. -/
variable (indeg : Nat → Nat) (f : Nat) (rec : Task → Region)

def joint (stops : List Nat) (pc : Nat) : Bool := indeg pc != 1 || stops.contains pc

/-- Code without a loop at `t.pc`. -/
def plain (t : Task) : Region :=
  let next (pc cnt : Nat) := rec { t with enter := 0, pc, cnt }
  match guardAt p (joint indeg t.stops) f t.pc with
  | some (g, y, n) =>
    if t.tail == some y || t.tail == some n then ⟨none, .one t.pc, t.cnt⟩
    else
      let a := next y 1
      let b := next n 1
      if a.out = b.out then match a.out with
        | .one m => .after (.ite g a.code b.code) (next m (a.cnt + b.cnt))
        | .many L => ⟨some (.ite g a.code b.code), .many L, 0⟩
      else
        let a := a.dyn p
        let b := b.dyn p
        ⟨some (.ite g a.1 b.1), .many (a.2 ++ b.2), 0⟩
  | none =>
    let r := chunk p (joint indeg t.stops) f t.pc
    if r.2.1 = 0 then ⟨none, .one t.pc, t.cnt⟩ else .after (.code r.1 r.2.1) (next r.2.2 1)

/-- A loop with header `t.pc`, if there is one. -/
def loopAt (t : Task) : Option Region :=
  let next (pc : Nat) := rec { t with enter := 0, pc, cnt := 1 }
  let stops := t.pc :: t.stops
  -- all other jumps to the header come from the body
  let whole (cnt : Nat) : Bool := t.enter == 1 || cnt + t.cnt == indeg t.pc
  let whileLoop : Option Region := match guardAt p (joint indeg stops) f t.pc with
    | some (g, y, n) =>
      let b := rec { stops, pc := y }
      if b.out = .one t.pc && whole b.cnt then some (.after (.loop g b.code) (next n))
      else
        let b := rec { stops, pc := n }
        if b.out = .one t.pc && whole b.cnt then some (.after (.loop { g with taken := !g.taken } b.code) (next y))
        else none
    | none => none
  match whileLoop with
  | some r => some r
  | none =>
    let b := rec { stops, tail := some t.pc, enter := 2, pc := t.pc }
    match b.out with
    | .many _ => none
    | .one m => match guardAt p (joint indeg stops) f m with
      | none => none
      | some (g, y, n) =>
        if y = t.pc && whole 1 then some (.after (.doWhile b.code g) (next n))
        else if n = t.pc && whole 1 then some (.after (.doWhile b.code { g with taken := !g.taken }) (next y))
        else none

end

/-- The region of a task; the first argument bounds how far it looks. -/
def region (indeg : Nat → Nat) : Nat → Task → Region
  | 0, t => ⟨none, .one t.pc, t.cnt⟩
  | f + 1, t =>
    let stay : Region := ⟨none, .one t.pc, t.cnt⟩
    if p.code.size ≤ t.pc then stay
    else if t.enter = 0 && t.stops.contains t.pc then stay
    else if t.enter = 2 || (t.enter = 0 && indeg t.pc == t.cnt) then plain p indeg f (region indeg f) t
    else match loopAt p indeg f (region indeg f) t with
      | some r => r
      | none => if t.enter = 0 then stay else plain p indeg f (region indeg f) { t with stops := t.pc :: t.stops }

/-! ## Dispatch -/

/-- Find the case of the index in `r11`; the cases are in order. -/
def tree : Nat → List (Nat × SbpfStmt) → SbpfStmt
  | _, [] => .code [] 0
  | _, [x] => x.2
  | 0, _ => .code [] 0
  | f + 1, xs =>
    let h := xs.length / 2
    let mid := ((xs.drop h).head?.map (·.1)).getD 0
    .ite { cond := .jlt, dst := scratch, src := .imm (.ofNat 32 mid), cost := 0 } (tree f (xs.take h)) (tree f (xs.drop h))

/-- Start at index 0 and run cases until the index is the end of the program. -/
def dispatch (xs : List (Nat × SbpfStmt)) : SbpfStmt :=
  .seq (setPc 0) (.loop { cond := .jne, dst := scratch, src := .imm (.ofNat 32 p.code.size), cost := 0 } (tree xs.length xs))

/-- A case: where it starts, what it does, and where it ends. -/
abbrev Case := Nat × SbpfStmt × List Nat

def Case.insert (c : Case) : List Case → List Case
  | [] => [c]
  | d :: ds => if c.1 < d.1 then c :: d :: ds else d :: Case.insert c ds

/-- Cases for the indices in the list and for all that these lead to. -/
def collect (build : Nat → SbpfStmt × List Nat) : Nat → List Nat → List Case → List Case
  | 0, _, done => done
  | _, [], done => done
  | f + 1, x :: todo, done =>
    if p.code.size ≤ x || done.any (·.1 == x) then collect build f todo done
    else
      let r := build x
      collect build f (r.2 ++ todo) (Case.insert (x, r) done)

/-- Do the cases fit together? -/
def casesOk (cs : List Case) : Bool :=
  decide ((cs.map (·.1)).Pairwise (· < ·)) && (cs.map (·.1)).contains 0 &&
    cs.all fun c => decide (c.1 < p.code.size) && c.2.1.paid && c.2.1.ok &&
      c.2.2.all fun m => m == p.code.size || (cs.map (·.1)).contains m

/-- One index as a case. -/
def single (x : Nat) : SbpfStmt × List Nat :=
  match guardAt p (fun _ => true) 1 x with
  | some (g, y, n) => (.ite g (setPc (cap p y)) (setPc (cap p n)), [cap p y, cap p n])
  | none =>
    let r := chunk p (fun _ => true) 1 x
    (.seq (.code r.1 r.2.1) (setPc (cap p r.2.2)), [cap p r.2.2])

def allCases : List Case := (List.range p.code.size).map fun x => (x, single p x)

/-- Where the program goes from an index. -/
def FlatSbpfProg.succs (pc : Nat) : List Nat := match p.code[pc]? with
  | some (.insn _) => [pc + 1]
  | some (.ja t) => [t]
  | some (.jcc _ _ _ t) => [t, pc + 1]
  | _ => []

/-- Which indices are reached from the start. -/
def reached : Array Bool :=
  let rec go : Nat → List Nat → Array Bool → Array Bool
    | 0, _, a | _, [], a => a
    | f + 1, x :: todo, a => if a.getD x true then go f todo a else go f (p.succs x ++ todo) (a.set! x true)
  go (3 * p.code.size + 3) [0] (Array.replicate p.code.size false)

/-- Jumps to an index from code that is reached, counting the step from an instruction to the next, and the start of the
program. -/
def indegrees : Array Nat :=
  let init := (Array.replicate p.code.size 0).modify 0 (· + 1)
  let reached := reached p
  (List.range p.code.size).foldl (fun (a : Array Nat) (pc : Nat) =>
    if reached.getD pc false then (p.succs pc).foldl (fun a t => a.modify t (· + 1)) a else a) init

/-- **A structured statement for a flat program.** -/
def structurize : SbpfStmt :=
  let indeg := indegrees p
  let fuel := 4 * p.code.size + 8
  let build (x : Nat) := region p (fun i => indeg.getD i 0) fuel { pc := x, enter := 1 }
  let r := build 0
  if r.out = .one p.code.size && r.code.ok then r.code
  else
    let cs := collect p (fun x => (build x).dyn p) fuel [0] []
    dispatch p ((if casesOk p cs then cs else allCases p).map fun c => (c.1, c.2.1))

/-- The same as blocks. -/
def structurizeSbpf : SbpfCfgProg := (structurize p).toProg p.memWords p.memBase 0

end LeanSpv.Sbpf
