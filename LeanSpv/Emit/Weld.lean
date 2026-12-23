import LeanSpv.Verify.KernelSound
import LeanSpv.Simt.Interface
import LeanSpv.Simt.Free

/-!
# When a lifted binary is the program it was made from (`LeanSpv.Emit.Weld`)

The emitter gives every id a new number, changes the order of the blocks and reads built-ins from input
variables; the lifter numbers everything again, turns each access chain into a byte offset and puts the
input variables into `Private` memory. `Weld` names the correspondence of ids and labels between a program
and a lifted kernel, and `Weld.ok` checks it: after a prologue, which is run symbolically, every block of
the program is the renamed block of the kernel, instruction by instruction.

`Weld.start` and `Weld.step` say what an accepted correspondence means: a lane of the kernel does what a lane
of the program does, with the same accesses to shared memory, whatever these return.

The check is for programs whose lanes do not interact: scalar arithmetic, access chains, loads, stores and
branches, without subgroup instructions, barriers and `OpPhi`.
-/

namespace LeanSpv.Emit

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt
open LeanSpv.Lift (BuiltInVar LiftedKernel)

/-! ## Symbolic execution of prologues -/

/-- A scalar that is known, or a component of a built-in. -/
inductive SymS where
  | val (s : Scalar)
  | input (v : BuiltInVar) (c : Nat)
  deriving DecidableEq

inductive Sym where
  | scalar (s : SymS)
  | comp (xs : List SymS)
  deriving DecidableEq

/-- What the built-ins of a lane are. -/
abbrev Inputs := BuiltInVar → Nat → BitVec 32

def SymS.den (η : Inputs) : SymS → Scalar
  | .val s => s
  | .input v c => .u32 (η v c)

def Sym.den (η : Inputs) : Sym → Value
  | .scalar s => .scalar (s.den η)
  | .comp xs => .comp (xs.map (·.den η))

/-- A 32-bit integer. -/
def SymS.isU32 : SymS → Bool
  | .val (.u32 _) => true
  | .input .. => true
  | _ => false

/-- As the content of memory. -/
def SymS.cell (η : Inputs) (s : SymS) : BitVec 64 := match s.den η with
  | .u32 v => v.setWidth 64
  | _ => 0

/-- A variable of the lane. -/
structure SBuf where
  sc    : StorageClass
  ty    : ElemTy
  cells : List (Option SymS)
  deriving DecidableEq

def SBuf.den (η : Inputs) (j : Nat) (b : SBuf) : Buffer := .ofWords b.sc j b.ty (b.cells.map (·.map (·.cell η)))

/-- Variables numbered from `j`. -/
def denFrom (η : Inputs) : Nat → List SBuf → Mem
  | _, [] => []
  | j, b :: bs => b.den η j :: denFrom η (j + 1) bs

/-- The registers and variables of a lane. -/
structure SState where
  regs : List (Id × Sym)
  bufs : List SBuf := []

def SState.th (η : Inputs) (S : SState) (d : Dyn) (pc : Nat) (prev : Id) (stack : List Frame) : Thread :=
  { dyn := d, pc, prev, stack, regs := S.regs.map fun (r, v) => (r, v.den η), priv := denFrom η 0 S.bufs }

def SState.scalar? (S : SState) (r : Id) : Option SymS := match S.regs.lookup r with
  | some (.scalar s) => some s
  | _ => none

/-- The variable and the element that a pointer to a 32-bit integer in the lane's memory points to. -/
def SState.elem? (S : SState) (p : Id) : Option (Nat × SBuf × Nat) := match S.scalar? p with
  | some (.val (.ptr ⟨sc, k, o, .u32⟩)) => match S.bufs[k]? with
    | some b => if b.sc = sc ∧ b.ty = .u32 ∧ (sc = .function ∨ sc = .private_) ∧ o % 4 = 0 ∧ o / 4 < b.cells.length then
        some (k, b, o / 4) else none
    | none => none
  | _ => none

def symStep (S : SState) : Instr → Option SState
  | .variable r sc ty n =>
    if sc = .function ∨ sc = .private_ then
      some ⟨(r, .scalar (.val (.ptr ⟨sc, S.bufs.length, 0, ty⟩))) :: S.regs, S.bufs ++ [⟨sc, ty, List.replicate n none⟩]⟩
    else none
  | .ptrChain r b off [] none => match S.scalar? b with
    | some (.val (.ptr p)) => some { S with regs := (r, .scalar (.val (.ptr { p with offset := p.offset + off }))) :: S.regs }
    | _ => none
  | .load r p _ => match S.elem? p with
    | some (_, b, i) => match b.cells[i]? with
      | some (some s) => if s.isU32 then some { S with regs := (r, .scalar s) :: S.regs } else none
      | _ => none
    | none => none
  | .store p v _ => match S.elem? p, S.scalar? v with
    | some (k, b, i), some s =>
      if s.isU32 then some { S with bufs := S.bufs.set k { b with cells := b.cells.set i (some s) } } else none
    | _, _ => none
  | .compositeConstruct r xs => match xs.mapM S.scalar? with
    | some ss => some { S with regs := (r, .comp ss) :: S.regs }
    | none => none
  | .compositeExtract r a i => match S.regs.lookup a with
    | some (.comp ss) => match ss[i]? with
      | some s => some { S with regs := (r, .scalar s) :: S.regs }
      | none => none
    | _ => none
  | _ => none

def symRun (S : SState) : List Instr → Option SState
  | [] => some S
  | i :: is => match symStep S i with
    | some S' => symRun S' is
    | none => none

section
variable {η : Inputs}

theorem denFrom_length (bs : List SBuf) : ∀ j, (denFrom η j bs).length = bs.length := by
  induction bs with
  | nil => intro _; rfl
  | cons b bs ih => intro j; simp [denFrom, ih]

theorem denFrom_append (bs cs : List SBuf) : ∀ j,
    denFrom η j (bs ++ cs) = denFrom η j bs ++ denFrom η (j + bs.length) cs := by
  induction bs with
  | nil => intro j; simp [denFrom]
  | cons b bs ih => intro j; simp [denFrom, ih, Nat.add_assoc, Nat.add_comm 1]

theorem denFrom_find {sc : StorageClass} {o : Nat} {ty : ElemTy} : ∀ (bs : List SBuf) (j k : Nat) (b : SBuf),
    bs[k]? = some b → b.sc = sc →
    (denFrom η j bs).find? (Mem.isAt ⟨sc, j + k, o, ty⟩) = some (b.den η (j + k))
  | [], _, _, _, h, _ => by simp at h
  | c :: bs, j, 0, b, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [denFrom, Mem.isAt, SBuf.den, Buffer.ofWords, hs]
  | c :: bs, j, k + 1, b, h, hs => by
    have := denFrom_find (o := o) (ty := ty) bs (j + 1) k b (by simpa using h) hs
    rw [show j + 1 + k = j + (k + 1) by omega] at this
    rw [denFrom, List.find?_cons]
    have hne : (j == j + (k + 1)) = false := by simp
    simp only [Mem.isAt, SBuf.den, Buffer.ofWords, hne, Bool.and_false]
    exact this

theorem denFrom_set {sc : StorageClass} {o : Nat} {ty : ElemTy} {v : BitVec 64} {b' : SBuf} : ∀ (bs : List SBuf) (j k : Nat) (b : SBuf),
    bs[k]? = some b → b.sc = sc → (b.den η (j + k)).store o ty v = b'.den η (j + k) →
    Mem.set (denFrom η j bs) ⟨sc, j + k, o, ty⟩ v = denFrom η j (bs.set k b')
  | [], _, _, _, h, _, _ => by simp at h
  | c :: bs, j, 0, b, h, hs, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have rest : ∀ (cs : List SBuf) (m : Nat), j < m → Mem.set (denFrom η m cs) ⟨sc, j, o, ty⟩ v = denFrom η m cs := by
      intro cs
      induction cs with
      | nil => intro _ _; rfl
      | cons d cs ih =>
        intro m hm
        have := ih (m + 1) (by omega)
        have hne : (m == j) = false := by simp; omega
        simp only [Mem.set] at this ⊢
        simp only [denFrom, List.map_cons, Mem.isAt, SBuf.den, Buffer.ofWords, hne, Bool.and_false, Bool.false_eq_true,
          ite_false]
        exact congrArg _ this
    have r := rest bs (j + 1) (by omega)
    have ha : Mem.isAt ⟨sc, j, o, ty⟩ (c.den η j) = true := by simp [Mem.isAt, SBuf.den, Buffer.ofWords, hs]
    simp only [Mem.set, Nat.add_zero] at r hb ⊢
    simp only [denFrom, List.map_cons, ha, ite_true, hb, List.set_cons_zero]
    exact congrArg _ r
  | c :: bs, j, k + 1, b, h, hs, hb => by
    have := denFrom_set (o := o) (ty := ty) (v := v) (b' := b') bs (j + 1) k b (by simpa using h) hs
      (by rw [show j + 1 + k = j + (k + 1) by omega]; exact hb)
    rw [show j + 1 + k = j + (k + 1) by omega] at this
    have hne : (j == j + (k + 1)) = false := by simp
    simp only [Mem.set] at this ⊢
    simp only [denFrom, List.map_cons, Mem.isAt, SBuf.den, Buffer.ofWords, hne, Bool.and_false, Bool.false_eq_true,
      ite_false, List.set_cons_succ]
    exact congrArg _ this

theorem lookup_den (r : Id) : ∀ l : List (Id × Sym),
    (l.map fun (r, v) => (r, v.den η)).lookup r = (l.lookup r).map (·.den η)
  | [] => rfl
  | (a, v) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_den r l

variable {S : SState} {d : Dyn} {pc : Nat} {prev : Id} {stack : List Frame}

theorem get_den {r : Id} {v : Sym} (h : S.regs.lookup r = some v) :
    (S.th η d pc prev stack).get r = .ok (v.den η) := by
  simp only [Thread.get, SState.th, lookup_den, h, Option.map_some, Res.ofOption_some]

theorem getS_den {r : Id} {s : SymS} (h : S.scalar? r = some s) :
    (S.th η d pc prev stack).getS r = .ok (s.den η) := by
  unfold SState.scalar? at h
  split at h
  · rename_i h'; cases h; unfold Thread.getS; rw [get_den h']; rfl
  · cases h

theorem getAll_den : ∀ {xs : List Id} {ss : List SymS}, xs.mapM S.scalar? = some ss →
    (S.th η d pc prev stack).getAll xs = .ok (ss.map fun s => .scalar (s.den η))
  | [], ss, h => by simp at h; subst h; rfl
  | x :: xs, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, h1, ss', h2, rfl⟩ := h
    have h1' : (S.th η d pc prev stack).get x = .ok (.scalar (s.den η)) := by
      unfold SState.scalar? at h1
      split at h1
      · rename_i h'; cases h1; exact get_den h'
      · cases h1
    simp only [Thread.getAll, h1', getAll_den h2, Res.ok_bind, List.map_cons]

theorem mapScalars_den : ∀ ss : List SymS,
    execInstr.mapScalars (ss.map fun s => Value.scalar (s.den η)) = .ok (ss.map (·.den η))
  | [] => rfl
  | s :: ss => by simp only [List.map_cons, execInstr.mapScalars, Value.asScalar, mapScalars_den ss, Res.ok_bind]

theorem isU32_den {s : SymS} (h : s.isU32 = true) : ∃ v, s.den η = .u32 v ∧ s.cell η = v.setWidth 64 := by
  unfold SymS.isU32 at h
  split at h
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · cases h

theorem elem_spec {p : Id} {k i : Nat} {b : SBuf} (h : S.elem? p = some (k, b, i)) : ∃ sc,
    S.scalar? p = some (.val (.ptr ⟨sc, k, 4 * i, .u32⟩)) ∧ S.bufs[k]? = some b ∧ b.sc = sc ∧ b.ty = .u32 ∧
      (Ptr.isPrivate ⟨sc, k, 4 * i, .u32⟩ = true) ∧ i < b.cells.length := by
  unfold SState.elem? at h
  split at h
  · rename_i sc k' o hp
    split at h
    · rename_i b' hb
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3, h4, h5⟩ := hc
        cases h
        have e : 4 * (o / 4) = o := by omega
        refine ⟨sc, by rw [e]; exact hp, hb, h1, h2, ?_, h5⟩
        rcases h3 with rfl | rfl <;> rfl
      · cases h
    · cases h
  · cases h

theorem at_den {sc : StorageClass} {k o : Nat} {ty : ElemTy} {b : SBuf} (hb : S.bufs[k]? = some b) (hs : b.sc = sc)
    (hp : Ptr.isPrivate ⟨sc, k, o, ty⟩ = true) :
    Mem.at? (denFrom η 0 S.bufs) ⟨sc, k, o, ty⟩ = some (b.den η k) := by
  have := denFrom_find (η := η) (o := o) (ty := ty) S.bufs 0 k b hb hs
  rw [Nat.zero_add] at this
  have hn : Ptr.isNull ⟨sc, k, o, ty⟩ = false := by
    simp only [Ptr.isPrivate, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with rfl | rfl <;> rfl
  simp only [Mem.at?, hn, Bool.false_eq_true, ite_false]; exact this

/-- A symbolic step is a step of the lane, for any built-ins and any shared memory. -/
theorem symStep_sound {i : Instr} {S' : SState} (h : symStep S i = some S') (mode : MemMode) (rv : Oracle) (m : Mem) :
    execInstr mode rv (S.th η d pc prev stack) m i = .ok (S'.th η d (pc + 1) prev stack, m, []) := by
  unfold symStep at h
  split at h
  · rename_i r sc ty n
    split at h
    · rename_i hc
      cases h
      simp only [execInstr, hc, ite_true, SState.th, Thread.def_, denFrom_length, denFrom_append, denFrom, SBuf.den,
        Nat.zero_add, List.map_replicate, Option.map_none, Nat.add_zero]
      rfl
    · cases h
  · split at h
    · rename_i hb
      cases h
      simp only [execInstr, getS_den hb, SymS.den, Res.ok_bind, Scalar.asPtr, Thread.chain, Option.getD_none]
      rfl
    · cases h
  · split at h
    · rename_i r p acc x k b j he
      split at h
      · rename_i s hs
        split at h
        · rename_i hu
          cases h
          obtain ⟨sc, h1, h2, h3, h4, h5, h6⟩ := elem_spec he
          obtain ⟨v, hv, hc⟩ := isU32_den (η := η) hu
          have hr : Mem.read (denFrom η 0 S.bufs) ⟨sc, k, 4 * j, .u32⟩ = .ok (v.setWidth 64) := by
            rw [Mem.read_ofWords (p := ⟨sc, k, 4 * j, .u32⟩) (sc := b.sc) (bi := k) (i := j)
              (cells := b.cells.map (·.map (·.cell η))) (v := v.setWidth 64) (by rw [at_den h2 h3 h5, SBuf.den, h4]) rfl
              (by simp [hs, hc])]
            exact congrArg _ (ElemTy.trunc_u32 v)
          have hr' : loadCell mode rv (S.th η d pc prev stack) m ⟨sc, k, 4 * j, .u32⟩ = .ok (v.setWidth 64) := by
            simp only [loadCell, h5, ite_true]; exact hr
          have h1' : (S.th η d pc prev stack).getS p = .ok (.ptr ⟨sc, k, 4 * j, .u32⟩) := getS_den h1
          have e : Scalar.ofCell .u32 (v.setWidth 64) = .u32 v := by
            simp only [Scalar.ofCell, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]
          simp only [execInstr, h1', Res.ok_bind, Scalar.asPtr, hr', readEvent, h5, ite_true, e, ← hv]
          rfl
        · cases h
      · cases h
    · cases h
  · split at h
    · rename_i p x acc _ _ k b j s he hx
      split at h
      · rename_i hu
        cases h
        obtain ⟨sc, h1, h2, h3, h4, h5, h6⟩ := elem_spec he
        obtain ⟨v, hv, hc⟩ := isU32_den (η := η) hu
        have hset : Mem.set (denFrom η 0 S.bufs) ⟨sc, k, 4 * j, .u32⟩ (v.setWidth 64) =
            denFrom η 0 (S.bufs.set k { b with cells := b.cells.set j (some s) }) := by
          have := denFrom_set (η := η) (o := 4 * j) (ty := .u32) (v := v.setWidth 64)
            (b' := { b with cells := b.cells.set j (some s) }) S.bufs 0 k b h2 h3 (by
              simp only [SBuf.den, h4]
              rw [show 4 * j = ElemTy.u32.bytes * j from rfl, Buffer.store_ofWords (by simpa using h6), List.map_set]
              simp only [Option.map_some, hc])
          rwa [Nat.zero_add] at this
        have hw : Mem.write (denFrom η 0 S.bufs) ⟨sc, k, 4 * j, .u32⟩ (v.setWidth 64) =
            .ok (denFrom η 0 (S.bufs.set k { b with cells := b.cells.set j (some s) })) := by
          rw [Mem.write_ofWords (p := ⟨sc, k, 4 * j, .u32⟩) (sc := b.sc) (bi := k) (i := j)
            (cells := b.cells.map (·.map (·.cell η))) _ (by rw [at_den h2 h3 h5, SBuf.den, h4]) rfl (by simpa using h6), hset]
        have hw' : storeCell (S.th η d pc prev stack) m ⟨sc, k, 4 * j, .u32⟩ (v.setWidth 64) =
            .ok (denFrom η 0 (S.bufs.set k { b with cells := b.cells.set j (some s) }), m) := by
          simp only [storeCell, h5, ite_true]
          show (do .ok (← Mem.write (denFrom η 0 S.bufs) _ _, m) : Res (Mem × Mem)) = _
          rw [hw]; rfl
        have h1' : (S.th η d pc prev stack).getS p = .ok (.ptr ⟨sc, k, 4 * j, .u32⟩) := getS_den h1
        have hx' : (S.th η d pc prev stack).getS x = .ok (.u32 v) := by rw [getS_den hx, hv]
        simp only [execInstr, h1', hx', Res.ok_bind, Scalar.asPtr, Scalar.toCell, ite_true, hw', writeEvent, h5]
        rfl
      · cases h
    · cases h
  · split at h
    · rename_i hs
      cases h
      simp only [execInstr, getAll_den hs, mapScalars_den, Res.ok_bind]
      rfl
    · cases h
  · split at h
    · rename_i ss ha
      split at h
      · rename_i s hs
        cases h
        simp only [execInstr, get_den ha, Sym.den, Res.ok_bind, List.getElem?_map, hs, Option.map_some, Res.ofOption_some]
        rfl
      · cases h
    · cases h
  · cases h

end

/-! ## Steps that involve no shared memory -/

/-- The lane gets from one state to the other whatever is in shared memory, and without accessing it. -/
inductive Quiet (prog : Prog) : Thread → Thread → Prop where
  | refl (th : Thread) : Quiet prog th th
  | head {a b c : Thread} : a.running = true → (∀ mode rv m, laneExec prog mode rv a m = .ok (b, m, [])) →
      Quiet prog b c → Quiet prog a c

theorem Quiet.trans {prog : Prog} {a b c : Thread} (h : Quiet prog a b) (h' : Quiet prog b c) : Quiet prog a c := by
  induction h with
  | refl => exact h'
  | head h1 h2 _ ih => exact .head h1 h2 (ih h')

theorem symRun_quiet {η : Inputs} {prog : Prog} {b : Block Instr} {d : Dyn} {prev : Id} {stack : List Frame} :
    ∀ (is : List Instr) {S S' : SState} (pc : Nat),
      (∀ j i, is[j]? = some i → siteAt prog d.label (pc + j) = some (.instr b i)) → symRun S is = some S' →
      Quiet prog (S.th η d pc prev stack) (S'.th η d (pc + is.length) prev stack)
  | [], S, S', pc, _, h => by cases h; exact .refl _
  | i :: is, S, S', pc, hs, h => by
    simp only [symRun] at h
    split at h
    · rename_i S₁ h1
      refine .head rfl (fun mode rv m => ?_) ?_ (b := S₁.th η d (pc + 1) prev stack)
      · have hs' : siteAt prog (S.th η d pc prev stack).dyn.label (S.th η d pc prev stack).pc = some (.instr b i) := hs 0 i rfl
        simp only [laneExec, hs']
        exact symStep_sound h1 mode rv m
      · have := symRun_quiet is (prev := prev) (stack := stack) (η := η) (pc + 1) (fun j i' hj => by
          rw [Nat.add_right_comm]; exact hs (j + 1) i' (by simpa using hj)) h
        rw [List.length_cons, show pc + (is.length + 1) = pc + 1 + is.length by omega]
        exact this
    · cases h

/-! ## The correspondence -/

/-- A correspondence between a program and a lifted kernel. -/
structure Weld where
  /-- Registers of the program with their registers in the kernel. -/
  pairs : List (Id × Id)
  rho   : IdMap Id
  rho_eq : rho = .ofList pairs
  /-- Registers of the kernel with their registers in the program. -/
  inv   : IdMap Id
  /-- Labels of the program to labels of the kernel. -/
  lam   : IdMap Id
  /-- Preloaded pointers with the type of what they point to. -/
  bases : List (Id × ElemTy)
  /-- Instructions of the prologue in the entry block of the program, and in that of the kernel's function. -/
  nv    : Nat
  nt    : Nat
  /-- Variables of the lane that only the kernel has. -/
  nx    : Nat

def shiftPtr (n : Nat) (p : Ptr) : Ptr := if p.isPrivate then { p with binding := p.binding + n } else p

/-- The kernel's value for a value of the program: its variables come `n` later. -/
def shift (n : Nat) : Value → Value
  | .scalar (.ptr p) => .scalar (.ptr (shiftPtr n p))
  | v => v

def shiftSym (n : Nat) : Sym → Sym
  | .scalar (.val (.ptr p)) => .scalar (.val (.ptr (shiftPtr n p)))
  | v => v

theorem shiftSym_den (n : Nat) (η : Inputs) (v : Sym) : (shiftSym n v).den η = shift n (v.den η) := by
  cases v with
  | comp => rfl
  | scalar s =>
    cases s with
    | input => rfl
    | val s => cases s <;> rfl

/-- Pointwise, for lists of the same length. -/
def allPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allPairs f as bs
  | _, _ => false

theorem allPairs_spec {α β : Type} {f : α → β → Bool} : ∀ {as : List α} {bs : List β}, allPairs f as bs = true →
    as.length = bs.length ∧ ∀ (j : Nat) (a : α), as[j]? = some a → ∃ b, bs[j]? = some b ∧ f a b = true
  | [], [], _ => ⟨rfl, by simp⟩
  | a :: as, b :: bs, h => by
    simp only [allPairs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := allPairs_spec h.2
    refine ⟨by simp [h1], fun j x hj => ?_⟩
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact ⟨b, rfl, h.1⟩
    | succ j => simpa using h2 j x (by simpa using hj)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

namespace Weld

variable (W : Weld)

def use (a a' : Id) : Bool := W.rho.get? a == some a'
/-- A result: the name in the kernel stands for no other register, and no preloaded pointer is replaced. -/
def def_ (r r' : Id) : Bool := W.rho.get? r == some r' && (W.bases.lookup r).isNone

def instr : Instr → Instr → Bool
  | .bin r o a b, .bin r' o' a' b' => o == o' && W.use a a' && W.use b b' && W.def_ r r'
  | .un r o a, .un r' o' a' => o == o' && W.use a a' && W.def_ r r'
  | .select r c a b, .select r' c' a' b' => W.use c c' && W.use a a' && W.use b b' && W.def_ r r'
  | .load r p x, .load r' p' x' => x == x' && W.use p p' && W.def_ r r'
  | .store p v x, .store p' v' x' => x == x' && W.use p p' && W.use v v'
  | .accessChain r b i, .ptrChain r' b' 0 [⟨i', st, none, false⟩] none =>
    W.use b b' && W.use i i' && W.def_ r r' && (W.bases.lookup b).any (·.bytes == st)
  | _, _ => false

def target (entry l l' : Id) : Bool := W.lam.get? l == some l' && l != entry

def term (entry : Id) : Term → Term → Bool
  | .branch l, .branch l' => W.target entry l l'
  | .branchCond c t f, .branchCond c' t' f' => W.use c c' && W.target entry t t' && W.target entry f f'
  | .switch s d cs, .switch s' d' cs' => W.use s s' && W.target entry d d' &&
      allPairs (fun x y => x.1 == y.1 && W.target entry x.2 y.2) cs cs'
  | .return_, .return_ => true
  | _, _ => false

def merge : MergeAnn → MergeAnn → Bool
  | .none, .none => true
  | .selectionMerge m, .selectionMerge m' => W.lam.get? m == some m'
  | .loopMerge m c, .loopMerge m' c' => W.lam.get? m == some m' && W.lam.get? c == some c'
  | _, _ => false

/-- Is `b'` the block `b`, from instruction `n` of `b` and `n'` of `b'` on? -/
def block (entry : Id) (n n' : Nat) (b b' : Block Instr) : Bool :=
  b.phis.isEmpty && b'.phis.isEmpty && W.merge b.merge b'.merge && W.term entry b.term b'.term &&
    decide (n ≤ b.body.length ∧ n' ≤ b'.body.length) && allPairs W.instr (b.body.drop n) (b'.body.drop n')

end Weld

/-- The built-in variable and component that a built-in of an interface is. -/
def inputOf : Simt.Builtin → BuiltInVar × Nat
  | .localInvocationIndex => (.localInvocationIndex, 0)
  | .globalInvocationIdX => (.globalInvocationId, 0)
  | .workgroupIdX => (.workgroupId, 0)
  | .subgroupInvocationId => (.subgroupLocalInvocationId, 0)
  | .subgroupSize => (.subgroupSize, 0)

def symPreload : Preload → Sym
  | .const c => .scalar (.val c)
  | .builtin b => .scalar (.input (inputOf b).1 (inputOf b).2)
  | .buffer n t => .scalar (.val (.ptr ⟨.storageBuffer, n, 0, t⟩))
  | .shared n t _ => .scalar (.val (.ptr ⟨.workgroup, n, 0, t⟩))

/-- Registers at the start of a program with interface `i`. -/
def sourceRegs (i : Interface) : List (Id × Sym) := i.preloads.map fun (r, p) => (r, symPreload p)

def symValue : Value → Sym
  | .scalar s => .scalar (.val s)
  | .comp xs => .comp (xs.map .val)

/-- Registers at the start of a lifted kernel. -/
def kernelRegs (k : LiftedKernel) : List (Id × Sym) :=
  k.builtIns.map (fun r => (r.reg, .scalar (.input r.var r.comp))) ++ k.consts.map fun (r, v) => (r, symValue v)

/-- The prologues, up to the instructions of the entry blocks that correspond: the state of the program, that of
the kernel, and the label of the entry block of the kernel's function. -/
def prologues (i : Interface) (g : Prog) (k : LiftedKernel) (nv nt : Nat) : Option (SState × SState × Id) := do
  let b ← g.block? g.entry
  let s ← symRun ⟨sourceRegs i, []⟩ (b.body.take nv)
  let b₀ ← k.prog.block? k.prog.entry
  let t₀ ← symRun ⟨kernelRegs k, []⟩ b₀.body
  match b₀.phis, b₀.term with
  | [], .branch l => do
    let b₁ ← k.prog.block? l
    let t ← symRun t₀ (b₁.body.take nt)
    some (s, t, l)
  | _, _ => none

/-- After the prologues, the kernel's lane has what the program's lane has. -/
def Weld.related (W : Weld) (s t : SState) : Bool :=
  decide (W.nx ≤ t.bufs.length) && decide (t.bufs.drop W.nx = s.bufs) &&
  (s.regs.all fun (r, v) => (W.rho.get? r).any fun r' => t.regs.lookup r' == some (shiftSym W.nx v)) &&
  W.bases.all fun (b, ty) => match s.regs.lookup b with
    | some (.scalar (.val (.ptr p))) => p.ty == ty
    | _ => false

/-- Is the kernel the program, renamed as `W` says? -/
def Weld.ok (W : Weld) (i : Interface) (g : Prog) (k : LiftedKernel) : Bool :=
  (W.pairs.all fun (a, a') => W.inv.get? a' == some a) && plainProg k.prog &&
  (match prologues i g k W.nv W.nt with
    | some (s, t, l) => W.related s t && W.lam.get? g.entry == some l
    | none => false) &&
  g.blocks.all fun b => match W.lam.get? b.label with
    | none => false
    | some l' => match k.prog.block? l' with
      | none => false
      | some b' => if b.label = g.entry then W.block g.entry W.nv W.nt b b' else W.block g.entry 0 0 b b'

/-! ### Finding it -/

/-- The register an instruction of a program and its kernel's instruction define. -/
def resultPair : Instr → Instr → Option (Id × Id)
  | .bin r .., .bin r' .. | .un r .., .un r' .. | .select r .., .select r' .. | .load r .., .load r' ..
  | .accessChain r .., .ptrChain r' .. => some (r, r')
  | _, _ => none

def isVariable : Instr → Bool
  | .variable .. => true
  | _ => false

/-- A correspondence, when the kernel's blocks after the first are those of the
program in the order `order`. Nothing is claimed about the result; `Weld.ok` decides. -/
def Weld.find (order : List (Block Instr)) (i : Interface) (g : Prog) (k : LiftedKernel) : Option Weld := do
  let blocks := order.zip (k.prog.blocks.drop 1)
  let b ← g.block? g.entry
  let (_, b₁) ← blocks.head?
  let nv := (b.body.takeWhile isVariable).length
  let nt := b₁.body.length + nv - b.body.length
  let (s, t, _) ← prologues i g k nv nt
  let nx := t.bufs.length - s.bufs.length
  let start := s.regs.filterMap fun (r, v) => (t.regs.find? (·.2 == shiftSym nx v)).map fun x => (r, x.1)
  let rest := blocks.flatMap fun (b, b') =>
    let (n, n') := if b.label = g.entry then (nv, nt) else (0, 0)
    ((b.body.drop n).zip (b'.body.drop n')).filterMap fun (x, y) => resultPair x y
  let pairs := start ++ rest
  let bases := i.preloads.filterMap fun
    | (r, .buffer _ ty) | (r, .shared _ ty _) => some (r, ty)
    | _ => none
  some { pairs := pairs, rho := .ofList pairs, rho_eq := rfl, inv := .ofList (pairs.map fun (a, b) => (b, a))
         lam := .ofList (blocks.map fun (b, b') => (b.label, b'.label)), bases := bases, nv := nv, nt := nt, nx := nx }

/-- The check as a whole. -/
def welded (order : List (Block Instr)) (i : Interface) (g : Prog) (k : LiftedKernel) : Bool :=
  match Weld.find order i g k with
  | some W => W.ok i g k
  | none => false

end LeanSpv.Emit
