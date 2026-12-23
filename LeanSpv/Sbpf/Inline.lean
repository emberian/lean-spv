import LeanSpv.Sbpf.Flat

/-!
# Calls by inlining (`LeanSpv.Sbpf.Inline`)

`inline p` has a copy of the program for each way in which calls can be nested: copy 0 for the start, and one for each
call that is reached in a copy. A copy knows its return address, so an `exit` is a jump to a fixed place. The registers
that a call keeps go to words behind the window, five for each open call.

Every copy is as long as the program, and instruction `pc` of copy `i` stands at `i * size + pc`. What a function never
reaches is an `exit` in its copies. If the program has no calls, there is one copy.

Recursion is cut off where the machine cuts it off, at `maxCalls` open calls. The number of copies may be exponential
in that; `FlatSbpfProg.Fits` bounds it, and `insts` stops when the bound is passed.
-/

namespace LeanSpv.Sbpf

namespace FlatSbpfProg

variable (p : FlatSbpfProg)

/-! ## What a function reaches -/

/-- Where a function goes on from an index; a call returns to the next one. -/
def next (pc : Nat) : List Nat := match p.code[pc]? with
  | some (.insn _) | some (.call _) => [pc + 1]
  | some (.ja t) => [t]
  | some (.jcc _ _ _ t) => [t, pc + 1]
  | _ => []

def isLive (a : Array Bool) (pc : Nat) : Bool := a.getD pc false

def search : Nat → List Nat → Array Bool → Array Bool
  | 0, _, a | _, [], a => a
  | f + 1, x :: todo, a => if isLive a x then search f todo a else search f (p.next x ++ todo) (a.setIfInBounds x true)

/-- Does the set contain `e` and all that is reached from it? -/
def closed (e : Nat) (a : Array Bool) : Bool :=
  isLive a e && (List.range p.code.size).all fun pc => !isLive a pc || (p.next pc).all (isLive a)

/-- The indices that the function at `e` reaches. -/
def reach (e : Nat) : Array Bool :=
  let a := p.search (3 * p.code.size + 3) [e] (.replicate p.code.size false)
  if p.closed e a then a else .replicate p.code.size true

/-- Is `e` 0 or the target of a call? -/
def entries : Array Bool :=
  p.code.foldl (fun a i => match i with
    | .call t => a.setIfInBounds t true
    | _ => a) ((Array.replicate p.code.size false).setIfInBounds 0 true)

/-- `reach` as a table. -/
def reachTable : Array (Option (Array Bool)) :=
  let es := p.entries
  (Array.range p.code.size).map fun e => if isLive es e then some (p.reach e) else none

def look (tab : Array (Option (Array Bool))) (e : Nat) : Array Bool := match tab[e]? with
  | some (some a) => a
  | _ => p.reach e

/-! ## Copies -/

/-- A copy: the function it is for, the number of open calls, and the index to return to. -/
structure Inst where
  entry : Nat
  depth : Nat
  ret   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Largest number of instructions of all copies together. -/
def maxCode : Nat := 2 ^ 20

/-- Largest number of words of the window and behind it. -/
def maxMem : Nat := 2 ^ 26

/-- The copies for the calls of copy `i`. -/
def kids (tab : Array (Option (Array Bool))) (i : Nat) (x : Inst) : List Inst :=
  if x.depth < p.maxCalls then
    let live := p.look tab x.entry
    (List.range p.code.size).filterMap fun pc => if isLive live pc then
      match p.code[pc]? with
      | some (.call t) => some ⟨t, x.depth + 1, i * p.code.size + (pc + 1)⟩
      | _ => none
      else none
  else []

/-- Add the copies for the calls of copy `i` and of those after it. -/
def grow (tab : Array (Option (Array Bool))) : Nat → Nat → Array Inst → Array Inst
  | 0, _, a => a
  | f + 1, i, a => match a[i]? with
    | none => a
    | some x => grow tab f (i + 1) (a ++ (p.kids tab i x).toArray)

def insts : Array Inst := p.grow p.reachTable (maxCode / p.code.size + 1) 0 #[⟨0, 0, 0⟩]

/-- The number of the copy `x`. `hint` tells by the return address where to look first. -/
def find (a : Array Inst) (hint : Array Nat) (x : Inst) : Nat :=
  let i := hint.getD x.ret 0
  if a[i]? = some x then i else a.toList.idxOf x

def hints (a : Array Inst) (n : Nat) : Array Nat :=
  a.toList.zipIdx.foldl (fun h (x, i) => h.setIfInBounds x.ret i) (.replicate n 0)

/-- Words behind the window. -/
def spills (a : Array Inst) : Nat := 5 * a.toList.foldr (fun x m => max x.depth m) 0

/-! ## Code -/

/-- Open a frame when `v` calls are open. -/
def opening (v : Nat) : List SbpfInsn :=
  [.spill (5 * v) 6, .spill (5 * v + 1) 7, .spill (5 * v + 2) 8, .spill (5 * v + 3) 9, .spill (5 * v + 4) 10,
    .alu .w64 .add 10 (.imm p.frameSize)]

/-- Close it. -/
def closing (v : Nat) : List SbpfInsn :=
  [.fill 6 (5 * v), .fill 7 (5 * v + 1), .fill 8 (5 * v + 2), .fill 9 (5 * v + 3), .fill 10 (5 * v + 4)]

/-- Instruction `pc` of copy `i`. -/
def copyInsn (tab : Array (Option (Array Bool))) (a : Array Inst) (hint : Array Nat) (i : Nat) (x : Inst) (pc : Nat) : JumpInsn :=
  let at_ (j pc : Nat) := j * p.code.size + pc
  if isLive (p.look tab x.entry) pc then match p.code[pc]? with
    | some (.insn s) => .insn s
    | some (.ja t) => .ja (at_ i t)
    | some (.jcc c d src t) => .jcc c d src (at_ i t)
    | some (.call t) =>
      if x.depth < p.maxCalls then .ja (at_ (find a hint ⟨t, x.depth + 1, at_ i (pc + 1)⟩) t) (p.opening x.depth)
      else .insn .trap
    | some .exit => if x.depth = 0 then .exit else .ja x.ret (closing (x.depth - 1))
    | none => .exit
  else .exit

/-- **The program without calls.** -/
def inline : JumpProg :=
  let tab := p.reachTable
  let a := p.insts
  let n := a.size * p.code.size
  let hint := hints a (n + 1)
  { code := .ofFn (n := n) fun j => match a[j.val / p.code.size]? with
      | some x => p.copyInsn tab a hint (j.val / p.code.size) x (j.val % p.code.size)
      | none => .exit
    memWords := p.memWords, memBase := p.memBase, spillWords := spills a }

/-- The compiler takes programs whose copies have at most `maxCode` instructions together, and whose window with the
words behind it has at most `maxMem` words. -/
structure Fits : Prop where
  code : p.insts.size * p.code.size ≤ maxCode
  mem  : p.memWords + spills p.insts ≤ maxMem

instance : Decidable p.Fits :=
  decidable_of_iff (p.insts.size * p.code.size ≤ maxCode ∧ p.memWords + spills p.insts ≤ maxMem)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Has the program no calls? -/
def callFree : Bool := p.code.all fun i => match i with
  | .call _ => false
  | _ => true

end FlatSbpfProg

end LeanSpv.Sbpf
