import LeanSpv.Sbpf.Jump

/-!
# Flat sBPF programs (`LeanSpv.Sbpf.Flat`)

A program as the verifier sees it: a list of instructions, a program counter and a stack of frames. Jumps and calls name
the index of their target, and may go anywhere. Every instruction costs one compute unit, paid before it runs.

A call keeps `r6` to `r10` of the caller in a new frame and adds `frameSize` to `r10`; an `exit` with a frame on the
stack restores them and goes on after the call, and without one it ends the program. A call beyond `maxCalls` open ones
ends the program with `callDepth`.

`final p pc s` is the state in which a run from `pc` ends; `runFuel` makes at most the given number of steps, and one
more than there are units is always enough.
-/

namespace LeanSpv.Sbpf

inductive FlatInsn where
  | insn (i : SbpfInsn)
  | ja (target : Nat)
  /-- `if dst <cond> src goto target` -/
  | jcc (cond : SbpfCond) (dst : SbpfReg) (src : SbpfSrc) (target : Nat)
  | call (target : Nat)
  | exit
  deriving DecidableEq, Repr, Inhabited

structure FlatSbpfProg where
  code     : Array FlatInsn
  memWords : Nat
  memBase  : BitVec 64 := 0x200000000
  /-- Calls that may be open at once. `solana-sbpf` stops at the 64th. -/
  maxCalls : Nat := 63
  /-- What a call adds to `r10`: `0x1000`, `0x2000` where frames have gaps, or 0 where functions move `r10` themselves. -/
  frameSize : BitVec 32 := 0x1000
  deriving Repr, Inhabited

/-- What a call keeps: where to go on, and the registers of the caller. -/
structure Frame where
  ret  : Nat
  regs : SbpfReg → BitVec 64

/-- `r6` to `r10` belong to the caller. -/
def saved (r : SbpfReg) : Bool := decide (6 ≤ r.val ∧ r.val ≤ 10)

def Frame.restore (fr : Frame) (s : SbpfState) : SbpfState :=
  { s with regs := fun r => if saved r then fr.regs r else s.regs r }

namespace FlatSbpfProg

variable (p : FlatSbpfProg)

/-- The memory window, for `stepInsn`. -/
def window : SbpfCfgProg := { blocks := [], memWords := p.memWords, memBase := p.memBase }

/-- The state at the start of a function. -/
def enter (s : SbpfState) : SbpfState := s.setReg 10 (s.regs 10 + p.frameSize.signExtend 64)

/-- Run at most this many instructions from `pc`, with these frames open. Beyond the last instruction there is nothing
to run. -/
def runFuel : Nat → Nat → List Frame → SbpfState → SbpfState
  | 0, _, _, s => s
  | f + 1, pc, fs, s => match p.code[pc]? with
    | none => s
    | some i =>
      if s.status ≠ 0 then s
      else if s.cu = 0 then { s with status := Status.outOfCu }
      else
        let s₁ := { s with cu := s.cu - 1 }
        match i with
        | .insn i =>
          let s₂ := stepInsn p.window s₁ i
          if s₂.status ≠ 0 then s₂ else runFuel f (pc + 1) fs s₂
        | .ja t => runFuel f t fs s₁
        | .jcc c d src t => runFuel f (if evalCond c (s₁.regs d) (src.val s₁) then t else pc + 1) fs s₁
        | .call t =>
          if fs.length < p.maxCalls then runFuel f t (⟨pc + 1, s₁.regs⟩ :: fs) (p.enter s₁)
          else { s₁ with status := Status.callDepth }
        | .exit => match fs with
          | [] => s₁
          | fr :: fs => runFuel f fr.ret fs (fr.restore s₁)

def final (pc : Nat) (s : SbpfState) : SbpfState := p.runFuel (s.cu.toNat + 1) pc [] s

/-- The final state of a lane. -/
def eval (s : SbpfInit) : SbpfState := p.final 0 s

end FlatSbpfProg

/-- An instruction of sBPF: it leaves `r11` alone, and is not one of those that the compiler adds. -/
def SbpfInsn.source : SbpfInsn → Bool
  | .spill .. | .fill .. | .trap => false
  | i => i.user

/-- What the sBPF verifier demands of the instruction at `pc` in a program of `n`: registers `r0` to `r10`, targets
in the program, and an end that is not run over. -/
def FlatInsn.ok (n pc : Nat) : FlatInsn → Bool
  | .insn i => i.source && decide (pc + 1 < n)
  | .ja t => decide (t < n)
  | .jcc _ d src t => d != scratch && src.user && decide (t < n) && decide (pc + 1 < n)
  | .call t => decide (t < n) && decide (pc + 1 < n)
  | .exit => true

/-- What the sBPF verifier guarantees. -/
def FlatSbpfProg.Verified (p : FlatSbpfProg) : Prop :=
  ∀ pc, (h : pc < p.code.size) → p.code[pc].ok p.code.size pc = true

instance (p : FlatSbpfProg) : Decidable p.Verified := inferInstanceAs (Decidable (∀ _, _))

theorem FlatSbpfProg.Verified.at {p : FlatSbpfProg} (hv : p.Verified) {pc : Nat} {i : FlatInsn} (h : p.code[pc]? = some i) :
    i.ok p.code.size pc = true := by
  obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp h; exact hv pc h1

end LeanSpv.Sbpf
