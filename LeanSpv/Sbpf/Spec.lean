import LeanSpv.Cfg.StructuredCfg

/-!
# An sBPF compute machine (`LeanSpv.Sbpf.Spec`)

Registers `r0..r11`, a word-addressed memory window, a compute-unit meter and an exit status, running
programs given as basic blocks with the merge annotations of SPIR-V structured control flow.

* Arithmetic follows `solana-sbpf` for v0 and v1: shift amounts are masked to the operand width,
  division and remainder by zero end the program with a fault, and of the 32-bit instructions `add`,
  `sub` and `mul` sign-extend their result while the others zero-extend it.
* `load` and `store` access 1, 2, 4 or 8 bytes, little endian, of the window that starts at `memBase`
  (`load_bytes`, `store_bytes`). The window is made of 64-bit words, and an access has to stay within one
  of them: any aligned access does, and so does a 32-bit access at offset 1 or a 16-bit access at offset
  5. An access that crosses into the next word, or leaves the window, is a fault.
* `spill` and `fill` move registers to and from words behind the window, which no address reaches. They
  and `trap` are not sBPF: `LeanSpv.Sbpf.Inline` makes them from calls.
* Compute units are charged per block, on entry: `cost`, by default one for each instruction and one for
  the terminator. A block that costs more than what is left does not run, and the program ends with
  `outOfCu`. Blocks may be free, as long as no loop is (`SbpfCfgProg.Progress`).

`status = 0` means running, and at the end a clean exit; every other value means that the lane has
stopped, and its state no longer changes. A lane may start stopped.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Cfg (MergeAnn)

/-- `r0 … r10`, and `r11`, which sBPF does not have: `LeanSpv.Sbpf.Structurize` keeps a program counter
there. -/
abbrev SbpfReg := Fin 12

inductive SbpfWidth where
  | w64 | w32
  deriving DecidableEq, Repr, Inhabited

/-- ALU operations; each exists at both widths (`add64`, `add32`, …). `neg` ignores its source. -/
inductive SbpfAluOp where
  | add | sub | mul | div | mod | or | and | lsh | rsh | arsh | xor | mov | neg
  deriving DecidableEq, Repr, Inhabited

/-- Widths of the byte swaps `be16`, `be32`, `be64`. -/
inductive SbpfBeWidth where
  | be16 | be32 | be64
  deriving DecidableEq, Repr, Inhabited

def SbpfBeWidth.bytes : SbpfBeWidth → Nat
  | .be16 => 2
  | .be32 => 4
  | .be64 => 8

inductive SbpfCond where
  | jeq | jne | jgt | jge | jlt | jle | jsgt | jsge | jslt | jsle | jset
  deriving DecidableEq, Repr, Inhabited

/-- A register or a sign-extended 32-bit immediate. -/
inductive SbpfSrc where
  | reg (r : SbpfReg)
  | imm (v : BitVec 32)
  deriving DecidableEq, Repr, Inhabited

/-- Widths of memory accesses. -/
inductive SbpfSize where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr, Inhabited

def SbpfSize.bytes : SbpfSize → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- The bits of an access at the low end of a word. -/
def SbpfSize.mask : SbpfSize → BitVec 64
  | .u8 => 0xff
  | .u16 => 0xffff
  | .u32 => 0xffffffff
  | .u64 => 0xffffffffffffffff

inductive SbpfInsn where
  | alu (w : SbpfWidth) (op : SbpfAluOp) (dst : SbpfReg) (src : SbpfSrc)
  | be (w : SbpfBeWidth) (dst : SbpfReg)
  | lddw (dst : SbpfReg) (v : BitVec 64)
  /-- `dst = *(size *)(base + off)`, zero-extended: `ldxb`, `ldxh`, `ldxw`, `ldxdw`. -/
  | load (size : SbpfSize) (dst base : SbpfReg) (off : BitVec 16)
  /-- `*(size *)(base + off) = src`: `stxb` to `stxdw`, and with an immediate `stb` to `stdw`. -/
  | store (size : SbpfSize) (base : SbpfReg) (off : BitVec 16) (src : SbpfSrc)
  /-- Word `k` behind the window becomes `src`. -/
  | spill (k : Nat) (src : SbpfReg)
  /-- `dst` becomes word `k` behind the window. -/
  | fill (dst : SbpfReg) (k : Nat)
  /-- Stop: too many calls are open. -/
  | trap
  deriving DecidableEq, Repr, Inhabited

inductive SbpfTerm where
  | exit
  | jmp (target : Id)
  /-- `if dst <cond> src goto ifTrue else goto ifFalse` -/
  | br (cond : SbpfCond) (dst : SbpfReg) (src : SbpfSrc) (ifTrue ifFalse : Id)
  deriving DecidableEq, Repr, Inhabited

/-- A basic block. `merge` marks the header of a selection (`if`) or of a loop. -/
structure SbpfBlock where
  label : Id
  merge : MergeAnn := .none
  body  : List SbpfInsn := []
  term  : SbpfTerm
  /-- Compute units. -/
  cost  : Nat := body.length + 1
  /-- For a block that is free, a number above those of its successors. -/
  hops  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A program; the first block is the entry. `memWords` is the size of the window in 64-bit words. -/
structure SbpfCfgProg where
  blocks   : List SbpfBlock
  memWords : Nat
  memBase  : BitVec 64 := 0x200000000
  /-- Words behind the window, for `spill` and `fill`. -/
  spillWords : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-! ## States -/

namespace Status

def running : BitVec 64 := 0
def outOfCu : BitVec 64 := 1
def divByZero : BitVec 64 := 2
def accessViolation : BitVec 64 := 3
def callDepth : BitVec 64 := 4

end Status

/-- `mem i` is word `i` of the window; the words from `memWords` on are for `spill` and `fill`. -/
structure SbpfState where
  regs   : SbpfReg → BitVec 64
  mem    : Nat → BitVec 64
  cu     : BitVec 64
  status : BitVec 64 := Status.running

/-- What a lane starts with. -/
abbrev SbpfInit := SbpfState

namespace SbpfState

def setReg (s : SbpfState) (r : SbpfReg) (v : BitVec 64) : SbpfState :=
  { s with regs := fun q => if q = r then v else s.regs q }

def setMem (s : SbpfState) (i : Nat) (v : BitVec 64) : SbpfState :=
  { s with mem := fun j => if j = i then v else s.mem j }

end SbpfState

def SbpfSrc.val (s : SbpfState) : SbpfSrc → BitVec 64
  | .reg r => s.regs r
  | .imm v => v.signExtend 64

/-! ## Instructions -/

/-- `none` is division by zero. -/
def evalAlu64 (op : SbpfAluOp) (a b : BitVec 64) : Option (BitVec 64) := match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .div => if b = 0 then none else some (a / b)
  | .mod => if b = 0 then none else some (a % b)
  | .or => some (a ||| b)
  | .and => some (a &&& b)
  | .lsh => some (a <<< (b &&& 63).toNat)
  | .rsh => some (a >>> (b &&& 63).toNat)
  | .arsh => some (a.sshiftRight (b &&& 63).toNat)
  | .xor => some (a ^^^ b)
  | .mov => some b
  | .neg => some (-a)

/-- The low halves are the operands. -/
def evalAlu32 (op : SbpfAluOp) (a b : BitVec 64) : Option (BitVec 64) :=
  let a := a.setWidth 32
  let b := b.setWidth 32
  match op with
  | .add => some ((a + b).signExtend 64)
  | .sub => some ((a - b).signExtend 64)
  | .mul => some ((a * b).signExtend 64)
  | .div => if b = 0 then none else some ((a / b).setWidth 64)
  | .mod => if b = 0 then none else some ((a % b).setWidth 64)
  | .or => some ((a ||| b).setWidth 64)
  | .and => some ((a &&& b).setWidth 64)
  | .lsh => some ((a <<< (b &&& 31).toNat).setWidth 64)
  | .rsh => some ((a >>> (b &&& 31).toNat).setWidth 64)
  | .arsh => some ((a.sshiftRight (b &&& 31).toNat).setWidth 64)
  | .xor => some ((a ^^^ b).setWidth 64)
  | .mov => some (b.setWidth 64)
  | .neg => some ((-a).setWidth 64)

def evalAlu : SbpfWidth → SbpfAluOp → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | .w64 => evalAlu64
  | .w32 => evalAlu32

/-- Byte `k` of the low `n` bytes of `x`, moved to its mirrored place. -/
def beTerm (n : Nat) (x : BitVec 64) (k : Nat) : BitVec 64 :=
  ((x >>> (8 * k)) &&& 0xff) <<< (8 * (n - 1 - k))

/-- The low `n` bytes of `x` in reverse order, zero-extended. -/
def byteSwap (n : Nat) (x : BitVec 64) : BitVec 64 :=
  (List.range n).foldl (fun acc k => acc ||| beTerm n x k) 0

/-- The word of the window in which an access at `addr` lies. -/
def wordAt (p : SbpfCfgProg) (w : SbpfSize) (addr : BitVec 64) : Option Nat :=
  let rel := (addr - p.memBase).toNat
  if rel % 8 + w.bytes ≤ 8 ∧ rel / 8 < p.memWords then some (rel / 8) else none

/-- The position of the first bit of an access in its word. -/
def bitAt (p : SbpfCfgProg) (addr : BitVec 64) : Nat := 8 * ((addr - p.memBase).toNat % 8)

/-- The bits of an access at bit `b` of the word `m`. -/
def SbpfSize.get (w : SbpfSize) (b : Nat) (m : BitVec 64) : BitVec 64 := (m >>> b) &&& w.mask

/-- The word `m` with the low bits of `v` at bit `b`. -/
def SbpfSize.put (w : SbpfSize) (b : Nat) (m v : BitVec 64) : BitVec 64 :=
  (m &&& ~~~(w.mask <<< b)) ||| ((v &&& w.mask) <<< b)

/-- Execute one instruction; a stopped lane does nothing. -/
def stepInsn (p : SbpfCfgProg) (s : SbpfState) (i : SbpfInsn) : SbpfState :=
  if s.status ≠ 0 then s else match i with
  | .alu w op d src => match evalAlu w op (s.regs d) (src.val s) with
    | some v => s.setReg d v
    | none => { s with status := Status.divByZero }
  | .be w d => s.setReg d (byteSwap w.bytes (s.regs d))
  | .lddw d v => s.setReg d v
  | .load w d b off => match wordAt p w (s.regs b + off.signExtend 64) with
    | some i => s.setReg d (w.get (bitAt p (s.regs b + off.signExtend 64)) (s.mem i))
    | none => { s with status := Status.accessViolation }
  | .store w b off src => match wordAt p w (s.regs b + off.signExtend 64) with
    | some i => s.setMem i (w.put (bitAt p (s.regs b + off.signExtend 64)) (s.mem i) (src.val s))
    | none => { s with status := Status.accessViolation }
  | .spill k r => if k < p.spillWords then s.setMem (p.memWords + k) (s.regs r) else s
  | .fill d k => if k < p.spillWords then s.setReg d (s.mem (p.memWords + k)) else s
  | .trap => { s with status := Status.callDepth }

def evalCond (c : SbpfCond) (a b : BitVec 64) : Bool := match c with
  | .jeq => a == b
  | .jne => a != b
  | .jgt => b.ult a
  | .jge => b.ule a
  | .jlt => a.ult b
  | .jle => a.ule b
  | .jsgt => b.slt a
  | .jsge => b.sle a
  | .jslt => a.slt b
  | .jsle => a.sle b
  | .jset => a &&& b != 0

/-! ## Blocks and programs -/

/-- Pay for a block, or stop. -/
def charge (cost : Nat) (s : SbpfState) : SbpfState :=
  if s.status ≠ 0 then s
  else if s.cu.toNat < cost then { s with status := Status.outOfCu }
  else { s with cu := s.cu - BitVec.ofNat 64 cost }

/-- Pay for a block and run its body. -/
def runBody (p : SbpfCfgProg) (b : SbpfBlock) (s : SbpfState) : SbpfState :=
  b.body.foldl (stepInsn p) (charge b.cost s)

/-- The block to run next; `none` ends the program. -/
def SbpfTerm.next (s : SbpfState) : SbpfTerm → Option Id
  | .exit => none
  | .jmp t => some t
  | .br c d src t f => some (if evalCond c (s.regs d) (src.val s) then t else f)

namespace SbpfCfgProg

def block? (p : SbpfCfgProg) (l : Id) : Option SbpfBlock := p.blocks.find? (·.label == l)

def entry (p : SbpfCfgProg) : Id := (p.blocks.head?.map (·.label)).getD 0

end SbpfCfgProg

/-- Run from block `l` for at most `fuel` blocks. -/
def runFrom (p : SbpfCfgProg) : Nat → Id → SbpfState → SbpfState
  | 0, _, s => s
  | fuel + 1, l, s => match p.block? l with
    | none => s
    | some b =>
      let s' := runBody p b s
      if s'.status ≠ 0 then s'
      else match b.term.next s' with
        | none => s'
        | some l' => runFrom p fuel l' s'

/-- The largest `hops` of a block. -/
def SbpfCfgProg.maxHops (p : SbpfCfgProg) : Nat := p.blocks.foldr (fun b m => max b.hops m) 0

/-- The `hops` of the block with label `l`. -/
def SbpfCfgProg.hopsAt (p : SbpfCfgProg) (l : Id) : Nat := ((p.block? l).map (·.hops)).getD 0

/-- Blocks a lane with `cu` units can run at most, starting at a block with this number of `hops`. -/
def SbpfCfgProg.bound (p : SbpfCfgProg) (cu hops : Nat) : Nat := cu * (p.maxHops + 1) + hops

/-- Every free block leads to blocks with fewer `hops`. -/
def SbpfCfgProg.Progress (p : SbpfCfgProg) : Prop :=
  ∀ b ∈ p.blocks, b.cost = 0 → ∀ s l, b.term.next s = some l → p.hopsAt l < b.hops

/-- The final state of a lane. The budget and `hops` bound the number of blocks; `runFrom_fuel` shows that
this much fuel is never exhausted. -/
def eval (p : SbpfCfgProg) (s : SbpfInit) : SbpfState :=
  runFrom p (p.bound s.cu.toNat p.maxHops + 1) p.entry s

/-! ## Facts about the machine -/

theorem stepInsn_stopped {p : SbpfCfgProg} {s : SbpfState} (h : s.status ≠ 0) (i : SbpfInsn) :
    stepInsn p s i = s := by
  simp only [stepInsn, ne_eq, h, not_false_eq_true, ite_true]

theorem foldl_stopped {p : SbpfCfgProg} {s : SbpfState} (h : s.status ≠ 0) (is : List SbpfInsn) :
    is.foldl (stepInsn p) s = s := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, stepInsn_stopped h, ih]

/-- A stopped lane stays as it is. -/
theorem runBody_stopped {p : SbpfCfgProg} {b : SbpfBlock} {s : SbpfState} (h : s.status ≠ 0) :
    runBody p b s = s := by
  have e : charge b.cost s = s := by simp only [charge, ne_eq, h, not_false_eq_true, ite_true]
  rw [runBody, e, foldl_stopped h]

theorem stepInsn_cu (p : SbpfCfgProg) (s : SbpfState) (i : SbpfInsn) : (stepInsn p s i).cu = s.cu := by
  unfold stepInsn
  split
  · rfl
  · cases i <;> simp only <;> (try split) <;> rfl

theorem foldl_cu (p : SbpfCfgProg) (is : List SbpfInsn) :
    ∀ s, (is.foldl (stepInsn p) s).cu = s.cu := by
  induction is with
  | nil => simp
  | cons i is ih => intro s; rw [List.foldl_cons, ih, stepInsn_cu]

/-- A block that is entered running and left running has been paid for. -/
theorem runBody_cu_lt {p : SbpfCfgProg} {b : SbpfBlock} {s : SbpfState}
    (h : (runBody p b s).status = 0) : (runBody p b s).cu.toNat + b.cost = s.cu.toNat := by
  have hs : s.status = 0 := by
    refine Classical.byContradiction fun hs => ?_
    rw [runBody_stopped hs] at h; exact hs h
  have hc : b.cost ≤ s.cu.toNat := by
    refine Classical.byContradiction fun hc => ?_
    have e : charge b.cost s = { s with status := Status.outOfCu } := by
      simp [charge, hs, Nat.lt_of_not_le hc]
    rw [runBody, e, foldl_stopped (by simp [Status.outOfCu])] at h
    simp [Status.outOfCu] at h
  have e : charge b.cost s = { s with cu := s.cu - BitVec.ofNat 64 b.cost } := by
    simp [charge, hs, Nat.not_lt.mpr hc]
  have := s.cu.isLt
  rw [runBody, foldl_cu, e]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem SbpfCfgProg.hopsAt_le (p : SbpfCfgProg) (l : Id) : p.hopsAt l ≤ p.maxHops := by
  unfold hopsAt block? maxHops
  generalize p.blocks = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.find?_cons, List.foldr_cons]
    split
    · simp only [Option.map_some, Option.getD_some]; exact Nat.le_max_left _ _
    · exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem SbpfCfgProg.block_hops {p : SbpfCfgProg} {l : Id} {b : SbpfBlock} (h : p.block? l = some b) :
    p.hopsAt l = b.hops := by simp [hopsAt, h]

/-- After a block that is left running, fewer blocks remain. -/
theorem bound_lt {p : SbpfCfgProg} (hp : p.Progress) {l l' : Id} {b : SbpfBlock} {s : SbpfState}
    (hb : p.block? l = some b) (hs : (runBody p b s).status = 0) (hn : b.term.next (runBody p b s) = some l') :
    p.bound (runBody p b s).cu.toNat (p.hopsAt l') < p.bound s.cu.toNat (p.hopsAt l) := by
  have hcu := runBody_cu_lt hs
  have hle := p.hopsAt_le l'
  unfold SbpfCfgProg.bound
  by_cases h0 : b.cost = 0
  · have := hp b (List.mem_of_find?_eq_some hb) h0 _ _ hn
    rw [SbpfCfgProg.block_hops hb, show (runBody p b s).cu.toNat = s.cu.toNat by omega]
    omega
  · have : (runBody p b s).cu.toNat + 1 ≤ s.cu.toNat := by omega
    have := Nat.mul_le_mul_right (p.maxHops + 1) this
    rw [Nat.succ_mul] at this
    omega

/-- More fuel than that makes no difference. -/
theorem runFrom_fuel {p : SbpfCfgProg} (hp : p.Progress) : ∀ {m n : Nat} {l : Id} {s : SbpfState},
    p.bound s.cu.toNat (p.hopsAt l) < m → p.bound s.cu.toNat (p.hopsAt l) < n → runFrom p m l s = runFrom p n l s
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | m + 1, n + 1, l, s, hm, hn => by
    simp only [runFrom]
    split
    · rfl
    · rename_i b hb
      split
      · rfl
      · rename_i hst
        split
        · rfl
        · rename_i l' hl'
          have := bound_lt hp hb (by simpa using hst) hl'
          exact runFrom_fuel hp (by omega) (by omega)

/-- `byteSwap` reverses bytes: bit `j` of byte `k` comes from bit `j` of byte `n - 1 - k`. -/
theorem getLsbD_byteSwap (w : SbpfBeWidth) (x : BitVec 64) (i : Nat) :
    (byteSwap w.bytes x).getLsbD i =
      (decide (i < 8 * w.bytes) && x.getLsbD (8 * (w.bytes - 1 - i / 8) + i % 8)) := by
  have term : ∀ n k i, k < n → n ≤ 8 → (beTerm n x k).getLsbD i =
      (decide (i / 8 = n - 1 - k) && x.getLsbD (8 * k + i % 8)) := by
    intro n k i hk hn
    have h255 : ∀ j, (0xff : BitVec 64).getLsbD j = decide (j < 8) := by
      intro j
      by_cases hj : j < 64
      · revert j; decide
      · simp [BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp hj), Nat.not_lt.mpr (by omega : 8 ≤ j)]
    simp only [beTerm, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h255]
    by_cases h : i / 8 = n - 1 - k
    · have h1 : i < 64 := by omega
      have h2 : ¬ i < 8 * (n - 1 - k) := by omega
      have h3 : i - 8 * (n - 1 - k) < 8 := by omega
      have h4 : i - 8 * (n - 1 - k) = i % 8 := by omega
      simp [h1, h2, h, h4]
      intro _; omega
    · simp only [h, decide_false, Bool.false_and]
      by_cases h2 : i < 8 * (n - 1 - k)
      · simp [h2]
      · have h3 : ¬ i - 8 * (n - 1 - k) < 8 := by omega
        simp [h3]
  have fold : ∀ (l : List Nat) (a : BitVec 64),
      (l.foldl (fun acc k => acc ||| beTerm w.bytes x k) a).getLsbD i =
        (a.getLsbD i || l.any fun k => (beTerm w.bytes x k).getLsbD i) := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih => intro a; rw [List.foldl_cons, ih]; simp [Bool.or_assoc]
  have hb : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have h0 : (0 : BitVec 64).getLsbD i = false := by simp
  rw [byteSwap, fold, h0, Bool.false_or]
  by_cases hi : i < 8 * w.bytes
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, hi, decide_true,
      Bool.true_and]
    constructor
    · rintro ⟨k, hk, h⟩
      rw [term _ _ _ hk hb.2] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : k = w.bytes - 1 - i / 8 := by omega
      rw [← this]; exact h.2
    · intro h
      refine ⟨w.bytes - 1 - i / 8, by omega, ?_⟩
      rw [term _ _ _ (by omega) hb.2, h]
      simp; omega
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, hi, decide_false,
      Bool.false_and, Bool.false_eq_true, iff_false]
    rintro ⟨k, hk, h⟩
    rw [term _ _ _ hk hb.2] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-! ## Memory as bytes -/

/-- Byte `a` of the window. -/
def SbpfState.byte (s : SbpfState) (a : Nat) : BitVec 8 := (s.mem (a / 8) >>> (8 * (a % 8))).setWidth 8

theorem SbpfSize.getLsbD_mask (w : SbpfSize) (i : Nat) : w.mask.getLsbD i = decide (i < 8 * w.bytes) := by
  by_cases hi : i < 64
  · revert i; cases w <;> decide
  · have : w.bytes ≤ 8 := by cases w <;> decide
    rw [BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp hi)]; simp; omega

theorem getLsbD_byte (s : SbpfState) (a j : Nat) : (s.byte a).getLsbD j = (decide (j < 8) && (s.mem (a / 8)).getLsbD (8 * (a % 8) + j)) := by
  simp only [SbpfState.byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

/-- **A load is little endian**: byte `k` of the register is byte `k` from the address on, and the others are 0. -/
theorem load_bytes {p : SbpfCfgProg} {s : SbpfState} {w : SbpfSize} {d b : SbpfReg} {off : BitVec 16} (h0 : s.status = 0)
    {a : Nat} (ha : (s.regs b + off.signExtend 64 - p.memBase).toNat = a) (hin : a % 8 + w.bytes ≤ 8 ∧ a / 8 < p.memWords) :
    ∃ v, stepInsn p s (.load w d b off) = s.setReg d v ∧
      ∀ k, k < 8 → (v >>> (8 * k)).setWidth 8 = if k < w.bytes then s.byte (a + k) else 0#8 := by
  refine ⟨w.get (8 * (a % 8)) (s.mem (a / 8)), ?_, fun k hk => ?_⟩
  · simp only [stepInsn, h0, wordAt, bitAt, ha, hin, ne_eq, not_true_eq_false, and_self, ite_true, ite_false]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [SbpfSize.get, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, w.getLsbD_mask]
    split
    · rw [getLsbD_byte, show (a + k) / 8 = a / 8 by omega, show 8 * ((a + k) % 8) + j = 8 * (a % 8) + (8 * k + j) by omega,
        decide_eq_true (show 8 * k + j < 8 * w.bytes by omega), Bool.and_true]
    · rw [decide_eq_false (show ¬ 8 * k + j < 8 * w.bytes by omega)]; simp

/-- **A store changes the bytes it names and no others.** -/
theorem store_bytes {p : SbpfCfgProg} {s : SbpfState} {w : SbpfSize} {b : SbpfReg} {off : BitVec 16} {src : SbpfSrc}
    (h0 : s.status = 0) {a : Nat} (ha : (s.regs b + off.signExtend 64 - p.memBase).toNat = a)
    (hin : a % 8 + w.bytes ≤ 8 ∧ a / 8 < p.memWords) : let s' := stepInsn p s (.store w b off src)
    s'.regs = s.regs ∧ s'.status = 0 ∧ s'.cu = s.cu ∧
      ∀ c, s'.byte c = if a ≤ c ∧ c < a + w.bytes then (src.val s >>> (8 * (c - a))).setWidth 8 else s.byte c := by
  have e : stepInsn p s (.store w b off src) = s.setMem (a / 8) (w.put (8 * (a % 8)) (s.mem (a / 8)) (src.val s)) := by
    simp only [stepInsn, h0, wordAt, bitAt, ha, hin, ne_eq, not_true_eq_false, and_self, ite_true, ite_false]
  simp only [e]
  refine ⟨rfl, h0, rfl, fun c => ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : (s.setMem (a / 8) (w.put (8 * (a % 8)) (s.mem (a / 8)) (src.val s))).mem (c / 8) =
      if c / 8 = a / 8 then w.put (8 * (a % 8)) (s.mem (a / 8)) (src.val s) else s.mem (c / 8) := rfl
  rw [getLsbD_byte, hm]
  by_cases hw : c / 8 = a / 8
  · have h64 : 8 * (c % 8) + j < 64 := by omega
    simp only [hw, ite_true, SbpfSize.put, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      w.getLsbD_mask, h64, decide_true, Bool.true_and]
    by_cases h1 : a ≤ c ∧ c < a + w.bytes
    · have h2 : ¬ 8 * (c % 8) + j < 8 * (a % 8) := by omega
      have h3 : 8 * (c % 8) + j - 8 * (a % 8) = 8 * (c - a) + j := by omega
      have h4 : 8 * (c - a) + j < 8 * w.bytes := by omega
      simp only [h1, and_self, ite_true, h2, h3, h4, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.not_true, Bool.and_false,
        Bool.false_or, Bool.and_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    · simp only [h1, ite_false, getLsbD_byte, hw]
      by_cases h2 : 8 * (c % 8) + j < 8 * (a % 8)
      · simp [h2]
      · have h4 : ¬ 8 * (c % 8) + j - 8 * (a % 8) < 8 * w.bytes := by omega
        simp [h4]
  · have h1 : ¬ (a ≤ c ∧ c < a + w.bytes) := by omega
    simp only [hw, h1, ite_false, getLsbD_byte]

#leanspv_verify_axioms load_bytes
#leanspv_verify_axioms store_bytes
#leanspv_verify_axioms runFrom_fuel
#leanspv_verify_axioms getLsbD_byteSwap

end LeanSpv.Sbpf
