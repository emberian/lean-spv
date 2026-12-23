import LeanSpv.Sbpf.Layout
import LeanSpv.Sbpf.Fragments

/-!
# Programs with jumps (`LeanSpv.Sbpf.Jump`)

A list of instructions and a program counter, without calls: what `LeanSpv.Sbpf.Inline` makes of a flat sBPF program.
Jumps name the index of their target, and may go anywhere. A jump can carry instructions that cannot fault, which is
how frames are opened and closed at the price of a call or an exit. Everything costs one compute unit, paid before it
runs.

`final p pc s` is the state in which a run from `pc` ends; `runFuel` makes at most the given number of steps, and one
more than there are units is always enough.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

inductive JumpInsn where
  | insn (i : SbpfInsn)
  /-- Do the moves and go to the target. -/
  | ja (target : Nat) (moves : List SbpfInsn := [])
  /-- `if dst <cond> src goto target` -/
  | jcc (cond : SbpfCond) (dst : SbpfReg) (src : SbpfSrc) (target : Nat)
  | exit
  deriving DecidableEq, Repr, Inhabited

structure JumpProg where
  code     : Array JumpInsn
  memWords : Nat
  memBase  : BitVec 64 := 0x200000000
  spillWords : Nat := 0
  deriving Repr, Inhabited

namespace JumpProg

variable (p : JumpProg)

/-- The memory window, for `stepInsn`. -/
def window : SbpfCfgProg := { blocks := [], memWords := p.memWords, memBase := p.memBase, spillWords := p.spillWords }

/-- Run at most this many instructions from `pc`. Beyond the last instruction there is nothing to run. -/
def runFuel : Nat → Nat → SbpfState → SbpfState
  | 0, _, s => s
  | f + 1, pc, s => match p.code[pc]? with
    | none => s
    | some i =>
      if s.status ≠ 0 then s
      else if s.cu = 0 then { s with status := Status.outOfCu }
      else
        let s₁ := { s with cu := s.cu - 1 }
        match i with
        | .insn i =>
          let s₂ := stepInsn p.window s₁ i
          if s₂.status ≠ 0 then s₂ else runFuel f (pc + 1) s₂
        | .ja t is => runFuel f t (is.foldl (stepInsn p.window) s₁)
        | .jcc c d src t => runFuel f (if evalCond c (s₁.regs d) (src.val s₁) then t else pc + 1) s₁
        | .exit => s₁

def final (pc : Nat) (s : SbpfState) : SbpfState := p.runFuel (s.cu.toNat + 1) pc s

/-- The final state of a lane. -/
def eval (s : SbpfInit) : SbpfState := p.final 0 s

end JumpProg

/-- The register that `Structurize` keeps a program counter in. -/
def scratch : SbpfReg := 11

def SbpfSrc.user : SbpfSrc → Bool
  | .reg r => r != scratch
  | .imm _ => true

/-- Does the instruction leave `r11` alone? -/
def SbpfInsn.user : SbpfInsn → Bool
  | .alu _ _ d src => d != scratch && src.user
  | .be _ d | .lddw d _ => d != scratch
  | .load _ d b _ => d != scratch && b != scratch
  | .store _ b _ src => b != scratch && src.user
  | .spill _ r | .fill r _ => r != scratch
  | .trap => true

/-- Can the instruction stop the lane? -/
def SbpfInsn.faults : SbpfInsn → Bool
  | .alu _ op _ _ => op.divides
  | .load .. | .store .. | .trap => true
  | _ => false

/-- What structurizing needs: `r11` is not used, and what a jump carries cannot fault. -/
def JumpInsn.user : JumpInsn → Bool
  | .insn i => i.user
  | .jcc _ d src _ => d != scratch && src.user
  | .ja _ is => is.all fun i => i.user && !i.faults
  | .exit => true

/-! ## Equal up to the scratch register -/

structure Eqv (s t : SbpfState) : Prop where
  regs   : ∀ r, r ≠ scratch → s.regs r = t.regs r
  mem    : s.mem = t.mem
  cu     : s.cu = t.cu
  status : s.status = t.status

/-- Both ran out of units, or they agree on everything but the scratch register. -/
structure Agree (s t : SbpfState) : Prop where
  status : s.status = t.status
  rest   : s.status ≠ Status.outOfCu → Eqv s t

theorem Eqv.agree {s t : SbpfState} (h : Eqv s t) : Agree s t := ⟨h.status, fun _ => h⟩

theorem Eqv.src {s t : SbpfState} (h : Eqv s t) {src : SbpfSrc} (hu : src.user = true) : src.val s = src.val t := by
  cases src with
  | reg r => exact h.regs r (by simpa [SbpfSrc.user] using hu)
  | imm => rfl

theorem Eqv.setReg {s t : SbpfState} (h : Eqv s t) (d : SbpfReg) (v : BitVec 64) : Eqv (s.setReg d v) (t.setReg d v) :=
  ⟨fun r hr => by simp only [SbpfState.setReg]; split <;> first | rfl | exact h.regs r hr, h.mem, h.cu, h.status⟩

theorem Eqv.fault {s t : SbpfState} (h : Eqv s t) (c : BitVec 64) : Eqv { s with status := c } { t with status := c } :=
  ⟨h.regs, h.mem, h.cu, rfl⟩

theorem Eqv.withCu {s t : SbpfState} (h : Eqv s t) (c : BitVec 64) : Eqv { s with cu := c } { t with cu := c } :=
  ⟨h.regs, h.mem, rfl, h.status⟩

theorem Eqv.step {p : SbpfCfgProg} {s t : SbpfState} (h : Eqv s t) {i : SbpfInsn} (hu : i.user = true) :
    Eqv (stepInsn p s i) (stepInsn p t i) := by
  unfold stepInsn
  rw [← h.status]
  split
  · exact h
  cases i with
  | alu w op d src =>
    simp only [SbpfInsn.user, Bool.and_eq_true, bne_iff_ne] at hu
    simp only [← h.regs d hu.1, ← h.src hu.2]
    split
    · exact h.setReg _ _
    · exact h.fault _
  | be w d =>
    simp only [SbpfInsn.user, bne_iff_ne] at hu
    simp only [← h.regs d hu]; exact h.setReg _ _
  | lddw d v => exact h.setReg _ _
  | load w d b off =>
    simp only [SbpfInsn.user, Bool.and_eq_true, bne_iff_ne] at hu
    simp only [← h.regs b hu.2]
    split
    · rw [← h.mem]; exact h.setReg _ _
    · exact h.fault _
  | store w b off src =>
    simp only [SbpfInsn.user, Bool.and_eq_true, bne_iff_ne] at hu
    simp only [← h.regs b hu.1, ← h.src hu.2]
    split
    · exact ⟨h.regs, by simp only [SbpfState.setMem, h.mem], h.cu, h.status⟩
    · exact h.fault _
  | spill k r =>
    simp only [SbpfInsn.user, bne_iff_ne] at hu
    simp only [← h.regs r hu]
    split
    · exact ⟨h.regs, by simp only [SbpfState.setMem, h.mem], h.cu, h.status⟩
    · exact h
  | fill d k =>
    simp only
    split
    · rw [← h.mem]; exact h.setReg _ _
    · exact h
  | trap => exact h.fault _

/-! ## Units do not matter to an instruction -/

theorem stepInsn_window {p q : SbpfCfgProg} (h1 : p.memWords = q.memWords) (h2 : p.memBase = q.memBase)
    (h3 : p.spillWords = q.spillWords) : stepInsn p = stepInsn q := by
  have e1 : wordAt p = wordAt q := by funext w a; simp only [wordAt, h1, h2]
  have e2 : bitAt p = bitAt q := by funext a; simp only [bitAt, h2]
  funext s i; unfold stepInsn; rw [e1, e2, h1, h3]

theorem stepInsn_withCu (p : SbpfCfgProg) (s : SbpfState) (c : BitVec 64) (i : SbpfInsn) :
    stepInsn p { s with cu := c } i = { stepInsn p s i with cu := c } := by
  have hsrc : ∀ src : SbpfSrc, src.val { s with cu := c } = src.val s := fun src => by cases src <;> rfl
  unfold stepInsn
  simp only
  split
  · rfl
  · cases i <;> simp only [hsrc] <;> first | rfl | (split <;> rfl)

theorem foldl_withCu (p : SbpfCfgProg) (is : List SbpfInsn) : ∀ (s : SbpfState) (c : BitVec 64),
    is.foldl (stepInsn p) { s with cu := c } = { is.foldl (stepInsn p) s with cu := c } := by
  induction is with
  | nil => intros; rfl
  | cons i is ih => intro s c; rw [List.foldl_cons, stepInsn_withCu, ih, List.foldl_cons]

theorem stepInsn_nofault {p : SbpfCfgProg} {s : SbpfState} {i : SbpfInsn} (h : i.faults = false) :
    (stepInsn p s i).status = s.status := by
  unfold stepInsn
  split
  · rfl
  cases i with
  | alu w op d src =>
    have hd : op.divides = false := h
    simp only [evalAlu_eq, hd, Bool.false_and, Bool.false_eq_true, ite_false]; rfl
  | load | store | trap => cases h
  | spill | fill => simp only; split <;> rfl
  | _ => rfl

theorem foldl_nofault {p : SbpfCfgProg} : ∀ {is : List SbpfInsn} {s : SbpfState}, (∀ i ∈ is, i.faults = false) →
    (is.foldl (stepInsn p) s).status = s.status
  | [], _, _ => rfl
  | i :: is, s, h => by
    rw [List.foldl_cons, foldl_nofault fun j hj => h j (List.mem_cons_of_mem _ hj), stepInsn_nofault (h i (List.mem_cons_self ..))]

/-! ## One step of a run -/

namespace JumpProg

variable {p : JumpProg}

theorem final_end {pc : Nat} {s : SbpfState} (h : p.code.size ≤ pc) : p.final pc s = s := by
  simp only [final, runFuel, Array.getElem?_eq_none h]

theorem final_broke {pc : Nat} {s : SbpfState} (h : pc < p.code.size) (hs : s.status = 0) (hc : s.cu.toNat = 0) :
    p.final pc s = { s with status := Status.outOfCu } := by
  have : s.cu = 0 := BitVec.eq_of_toNat_eq hc
  simp only [final, runFuel, Array.getElem?_eq_getElem h, hs, this, ne_eq, not_true_eq_false, ite_false, ite_true]

theorem pay {s : SbpfState} (hc : s.cu.toNat ≠ 0) : (s.cu - 1).toNat + 1 = s.cu.toNat := by
  have := s.cu.isLt
  rw [BitVec.toNat_sub]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  omega

/-- A step that is paid for. -/
theorem final_step {pc : Nat} {s : SbpfState} {i : JumpInsn} (h : p.code[pc]? = some i) (hs : s.status = 0)
    (hc : s.cu.toNat ≠ 0) : p.final pc s = match i with
      | .insn i => if (stepInsn p.window { s with cu := s.cu - 1 } i).status ≠ 0 then stepInsn p.window { s with cu := s.cu - 1 } i
          else p.final (pc + 1) (stepInsn p.window { s with cu := s.cu - 1 } i)
      | .ja t is => p.final t (is.foldl (stepInsn p.window) { s with cu := s.cu - 1 })
      | .jcc c d src t => p.final (if evalCond c (s.regs d) (src.val s) then t else pc + 1) { s with cu := s.cu - 1 }
      | .exit => { s with cu := s.cu - 1 } := by
  have h0 : ¬ s.cu = 0 := fun e => hc (by rw [e]; rfl)
  have hsrc : ∀ src : SbpfSrc, src.val { s with cu := s.cu - 1 } = src.val s := fun src => by cases src <;> rfl
  have hp := pay hc
  have hs' : (s.status ≠ 0) = False := by simp [hs]
  conv => lhs; unfold final; unfold runFuel
  simp only [h, hs', h0, ite_false]
  cases i <;> simp only [final, stepInsn_cu, foldl_cu, hp, hsrc]

end JumpProg

/-! ## One block of a run -/

namespace SbpfCfgProg

/-- The final state of a run from block `l`. -/
def final (q : SbpfCfgProg) (l : Id) (s : SbpfState) : SbpfState := runFrom q (q.bound s.cu.toNat q.maxHops + 1) l s

variable {q : SbpfCfgProg}

theorem final_block (hq : q.Progress) {l : Id} {b : SbpfBlock} (hb : q.block? l = some b) (s : SbpfState) :
    q.final l s = if (runBody q b s).status ≠ 0 then runBody q b s else match b.term.next (runBody q b s) with
      | none => runBody q b s
      | some l' => q.final l' (runBody q b s) := by
  have hle := fun (l : Id) (c : Nat) => Nat.add_le_add_left (q.hopsAt_le l) (c * (q.maxHops + 1))
  unfold final
  conv => lhs; unfold runFrom
  simp only [hb]
  split
  · rfl
  · rename_i hs
    split
    · rename_i hn; simp only [hn]
    · rename_i l' hl'
      simp only [hl']
      have h1 := bound_lt hq hb (by simpa using hs) hl'
      have h2 := hle l s.cu.toNat
      have h3 := hle l' (runBody q b s).cu.toNat
      exact runFrom_fuel hq (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_succ_of_le h3)

/-- A free block without instructions only leads on. -/
theorem final_free (hq : q.Progress) {b : SbpfBlock} (hb : q.block? b.label = some b) (h0 : b.cost = 0) (hi : b.body = [])
    {l' : Id} (ht : b.term = .jmp l') {s : SbpfState} (hs : s.status = 0) : q.final b.label s = q.final l' s := by
  have e : runBody q b s = s := by
    rw [runBody, hi, h0]
    obtain ⟨_, _, _, st⟩ := s
    simp only at hs; subst hs
    simp [charge]
  rw [final_block hq hb, e, ht]
  simp only [hs, SbpfTerm.next, ne_eq, not_true_eq_false, ite_false]

end SbpfCfgProg

end LeanSpv.Sbpf
