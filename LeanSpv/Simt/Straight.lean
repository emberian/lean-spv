import LeanSpv.Simt.Solo

/-!
# Straight-line code of one lane (`LeanSpv.Simt.Straight`)

`runL` executes a list of instructions on the part of a lane's state that straight-line code changes:
registers, the lane's 64-bit `Function` variables, and the storage buffer. It is defined only where
nothing is undefined and every buffer access is to an owned element. `runL_sound` turns such a run
into a solo run of the SIMT-Step semantics.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

/-- `vals` holds the variables, `cells` the storage buffer. -/
structure LC where
  regs  : List (Id × Value)
  vals  : Cells
  cells : Cells

/-- Single-element variables, numbered from `j`. -/
def privFrom : Nat → Cells → Mem
  | _, [] => []
  | j, v :: vs => .ofWords .function j .u64 [v] :: privFrom (j + 1) vs

/-- Pointer to variable `k`. -/
def varPtr (k : Nat) : Scalar := .ptr ⟨.function, k, 0, .u64⟩

/-- Pointer to element `i` of the storage buffer. -/
def cellPtr (i : Nat) : Scalar := .ptr ⟨.storageBuffer, 0, 8 * i, .u64⟩

theorem privFrom_length (vs : Cells) : ∀ j, (privFrom j vs).length = vs.length := by
  induction vs with
  | nil => intro _; rfl
  | cons v vs ih => intro j; simp [privFrom, ih]

theorem privFrom_append (vs : Cells) (v : Option (BitVec 64)) : ∀ j,
    privFrom j (vs ++ [v]) = privFrom j vs ++ [.ofWords .function (j + vs.length) .u64 [v]] := by
  induction vs with
  | nil => intro _; rfl
  | cons w vs ih => intro j; simp [privFrom, ih, Nat.add_assoc, Nat.add_comm 1]

theorem privFrom_find (vs : Cells) : ∀ (j k : Nat) (v : Option (BitVec 64)), vs[k]? = some v →
    (privFrom j vs).find? (Mem.isAt ⟨.function, j + k, 0, .u64⟩) =
      some (.ofWords .function (j + k) .u64 [v]) := by
  induction vs with
  | nil => intro j k v h; simp at h
  | cons w vs ih =>
    intro j k v h
    cases k with
    | zero => simp at h; subst h; simp [privFrom, Mem.isAt, Buffer.ofWords]
    | succ k =>
      have := ih (j + 1) k v (by simpa using h)
      rw [show j + (k + 1) = j + 1 + k by omega]
      rw [privFrom, List.find?_cons]
      have hne : (j == j + 1 + k) = false := by simp; omega
      simp only [Mem.isAt, Buffer.ofWords, hne, Bool.and_false]
      exact this

theorem privFrom_set_ge (vs : Cells) (v : BitVec 64) : ∀ (j m : Nat), m < j →
    Mem.set (privFrom j vs) ⟨.function, m, 0, .u64⟩ v = privFrom j vs := by
  induction vs with
  | nil => intro _ _ _; rfl
  | cons w vs ih =>
    intro j m h
    have hne : (j == m) = false := by simp; omega
    have := ih (j + 1) m (by omega)
    simp only [Mem.set] at this ⊢
    simp only [privFrom, List.map_cons, Mem.isAt, Buffer.ofWords, hne, Bool.and_false, Bool.false_eq_true, ite_false]
    exact congrArg _ this

theorem privFrom_set (vs : Cells) (v : BitVec 64) : ∀ (j k : Nat), k < vs.length →
    Mem.set (privFrom j vs) ⟨.function, j + k, 0, .u64⟩ v = privFrom j (vs.set k (some v)) := by
  induction vs with
  | nil => intro j k h; simp at h
  | cons w vs ih =>
    intro j k h
    cases k with
    | zero =>
      have := privFrom_set_ge vs v (j + 1) j (by omega)
      simp only [Mem.set] at this ⊢
      have hs : (Buffer.ofWords .function j .u64 [w]).store 0 .u64 v =
          .ofWords .function j .u64 [some v] := Buffer.store_ofWords (i := 0) (by simp) v
      have ha : Mem.isAt ⟨.function, j, 0, .u64⟩ (.ofWords .function j .u64 [w]) = true := by
        simp [Mem.isAt, Buffer.ofWords]
      simp only [privFrom, List.map_cons, Nat.add_zero, ha, hs, ite_true, List.set_cons_zero]
      exact congrArg _ this
    | succ k =>
      have hne : (j == j + (k + 1)) = false := by simp
      have := ih (j + 1) k (by simpa using h)
      rw [show j + 1 + k = j + (k + 1) by omega] at this
      simp only [Mem.set] at this ⊢
      simp only [privFrom, List.map_cons, Mem.isAt, Buffer.ofWords, hne, Bool.and_false, Bool.false_eq_true, ite_false,
        List.set_cons_succ]
      exact congrArg _ this

namespace LC

def getS (σ : LC) (r : Id) : Option Scalar := match σ.regs.lookup r with
  | some (.scalar s) => some s
  | _ => none

/-- Bind a scalar result. -/
def bind (σ : LC) (r : Id) (s : Scalar) : LC := { σ with regs := (r, .scalar s) :: σ.regs }

def setVal (σ : LC) (k : Nat) (v : BitVec 64) : LC := { σ with vals := σ.vals.set k (some v) }

def setCell (σ : LC) (i : Nat) (v : BitVec 64) : LC := { σ with cells := σ.cells.set i (some v) }

@[simp] theorem getS_bind (σ : LC) (r r' : Id) (s : Scalar) :
    (σ.bind r s).getS r' = if r' = r then some s else σ.getS r' := by
  unfold getS bind
  by_cases h : r' = r
  · subst h; simp
  · simp [List.lookup_cons, h, beq_eq_false_iff_ne.mpr h]

@[simp] theorem vals_bind (σ : LC) (r : Id) (s : Scalar) : (σ.bind r s).vals = σ.vals := rfl
@[simp] theorem cells_bind (σ : LC) (r : Id) (s : Scalar) : (σ.bind r s).cells = σ.cells := rfl
@[simp] theorem getS_setVal (σ : LC) (k : Nat) (v : BitVec 64) (r : Id) :
    (σ.setVal k v).getS r = σ.getS r := rfl
@[simp] theorem getS_setCell (σ : LC) (k : Nat) (v : BitVec 64) (r : Id) :
    (σ.setCell k v).getS r = σ.getS r := rfl
@[simp] theorem vals_setVal (σ : LC) (k : Nat) (v : BitVec 64) :
    (σ.setVal k v).vals = σ.vals.set k (some v) := rfl
@[simp] theorem cells_setVal (σ : LC) (k : Nat) (v : BitVec 64) :
    (σ.setVal k v).cells = σ.cells := rfl
@[simp] theorem vals_setCell (σ : LC) (k : Nat) (v : BitVec 64) :
    (σ.setCell k v).vals = σ.vals := rfl
@[simp] theorem cells_setCell (σ : LC) (k : Nat) (v : BitVec 64) :
    (σ.setCell k v).cells = σ.cells.set k (some v) := rfl

/-- The lane at `pc` of dynamic block `d`. -/
def th (σ : LC) (d : Dyn) (pc : Nat) (prev : Id) (stack : List Frame) (po : Nat) : Thread :=
  { dyn := d, pc, prev, stack, regs := σ.regs, priv := privFrom 0 σ.vals, po }

theorem get_th {σ : LC} {d : Dyn} {pc : Nat} {prev : Id} {stack : List Frame} {po : Nat} {r : Id}
    {s : Scalar} (h : σ.getS r = some s) : (σ.th d pc prev stack po).get r = .ok (.scalar s) := by
  unfold getS at h
  unfold Thread.get th
  split at h
  · rename_i h'; cases h; simp [h']
  · cases h

theorem getScalar_th {σ : LC} {d : Dyn} {pc : Nat} {prev : Id} {stack : List Frame} {po : Nat}
    {r : Id} {s : Scalar} (h : σ.getS r = some s) : (σ.th d pc prev stack po).getS r = .ok s := by
  unfold Thread.getS; rw [get_th h]; rfl

end LC

/-- One instruction. -/
def run1 (q : Nat → Bool) (σ : LC) : Instr → Option LC
  | .bin r op a b => match σ.getS a, σ.getS b with
    | some x, some y => match evalBin op x y with
      | .ok v => some (σ.bind r v)
      | .ub _ => none
    | _, _ => none
  | .un r op a => match σ.getS a with
    | some x => match evalUn op x with
      | .ok v => some (σ.bind r v)
      | .ub _ => none
    | none => none
  | .select r c a b => match σ.getS c, σ.getS a, σ.getS b with
    | some (.bool c), some v, some w => some (σ.bind r (if c then v else w))
    | _, _, _ => none
  | .accessChain r b i => match σ.getS b, σ.getS i with
    | some (.ptr p), some (.u32 i) =>
      some (σ.bind r (.ptr { p with offset := p.offset + p.ty.bytes * i.toNat }))
    | _, _ => none
  | .variable r .function .u64 1 => some { σ.bind r (varPtr σ.vals.length) with vals := σ.vals ++ [none] }
  | .load r p _ => match σ.getS p with
    | some (.ptr ⟨.function, k, 0, .u64⟩) => match σ.vals[k]? with
      | some (some v) => some (σ.bind r (.u64 v))
      | _ => none
    | some (.ptr ⟨.storageBuffer, 0, o, .u64⟩) =>
      if o % 8 = 0 ∧ q (o / 8) = true then match σ.cells[o / 8]? with
        | some (some v) => some (σ.bind r (.u64 v))
        | _ => none
      else none
    | _ => none
  | .store p v _ => match σ.getS p, σ.getS v with
    | some (.ptr ⟨.function, k, 0, .u64⟩), some (.u64 v) =>
      if k < σ.vals.length then some (σ.setVal k v) else none
    | some (.ptr ⟨.storageBuffer, 0, o, .u64⟩), some (.u64 v) =>
      if o % 8 = 0 ∧ q (o / 8) = true ∧ o / 8 < σ.cells.length then some (σ.setCell (o / 8) v)
      else none
    | _, _ => none
  | _ => none

/-- A list of instructions. -/
def runL (q : Nat → Bool) : LC → List Instr → Option LC
  | σ, [] => some σ
  | σ, i :: is => match run1 q σ i with
    | some σ' => runL q σ' is
    | none => none

theorem runL_append {q : Nat → Bool} {σ σ' : LC} {is js : List Instr} (h : runL q σ is = some σ') :
    runL q σ (is ++ js) = runL q σ' js := by
  induction is generalizing σ with
  | nil => simp only [runL, Option.some.injEq] at h; subst h; rfl
  | cons i is ih =>
    simp only [runL, List.cons_append] at h ⊢
    split at h
    · rename_i hi; simp only [ih h]
    · cases h

/-- `P` holds after running the instructions. -/
def wp (q : Nat → Bool) : List Instr → (LC → Prop) → LC → Prop
  | [], P, σ => P σ
  | i :: is, P, σ => ∃ σ', run1 q σ i = some σ' ∧ wp q is P σ'

theorem wp_iff {q : Nat → Bool} {P : LC → Prop} : ∀ {is : List Instr} {σ : LC},
    wp q is P σ ↔ ∃ σ', runL q σ is = some σ' ∧ P σ'
  | [], σ => by simp [wp, runL]
  | i :: is, σ => by
    simp only [wp, runL]
    cases h : run1 q σ i with
    | none => simp
    | some σ₁ => simp [wp_iff (is := is)]

theorem wp_append {q : Nat → Bool} {P : LC → Prop} {js : List Instr} : ∀ {is : List Instr} {σ : LC},
    wp q (is ++ js) P σ ↔ wp q is (wp q js P) σ
  | [], σ => Iff.rfl
  | i :: is, σ => by simp only [List.cons_append, wp, wp_append (is := is)]

theorem wp_mono {q : Nat → Bool} {P Q : LC → Prop} (h : ∀ σ, P σ → Q σ) :
    ∀ {is : List Instr} {σ : LC}, wp q is P σ → wp q is Q σ
  | [], _, hp => h _ hp
  | _ :: _, _, ⟨σ', h1, h2⟩ => ⟨σ', h1, wp_mono h h2⟩

/-- A step that touches no memory. -/
theorem LStep.pure {q : Nat → Bool} {prog : Prog} {th th' : Thread} {c : Cells}
    (h : ∀ rv m, laneExec prog .sc rv th m = .ok (th', m, [])) : LStep q prog th c th' c :=
  fun d ha rv => ⟨th', d, [], h rv _, rfl, by simp, ha, .refl _ _⟩

theorem at_priv {vs : Cells} {k : Nat} {v : Option (BitVec 64)} (h : vs[k]? = some v) :
    Mem.at? (privFrom 0 vs) ⟨.function, k, 0, .u64⟩ = some (.ofWords .function k .u64 [v]) := by
  have := privFrom_find vs 0 k v h
  rw [Nat.zero_add] at this
  exact this

theorem read_priv {vs : Cells} {k : Nat} {v : BitVec 64} (h : vs[k]? = some (some v)) :
    Mem.read (privFrom 0 vs) ⟨.function, k, 0, .u64⟩ = .ok v := by
  rw [Mem.read_ofWords (p := ⟨.function, k, 0, .u64⟩) (i := 0) (at_priv h) rfl rfl, ElemTy.trunc_u64]

theorem write_priv {vs : Cells} {k : Nat} (h : k < vs.length) (v : BitVec 64) :
    Mem.write (privFrom 0 vs) ⟨.function, k, 0, .u64⟩ v = .ok (privFrom 0 (vs.set k (some v))) := by
  have h4 := privFrom_set vs v 0 k h
  rw [Nat.zero_add] at h4
  rw [Mem.write_ofWords (p := ⟨.function, k, 0, .u64⟩) (i := 0) v
    (at_priv (List.getElem?_eq_getElem h)) rfl (by simp), h4]

theorem read_ssbo {c : Cells} {o : Nat} {v : BitVec 64} (h8 : o % 8 = 0)
    (h : c[o / 8]? = some (some v)) : Mem.read (ssbo c) ⟨.storageBuffer, 0, o, .u64⟩ = .ok v := by
  rw [Mem.read_ofWords (p := ⟨.storageBuffer, 0, o, .u64⟩) (i := o / 8) (cells := c) rfl
    (by simp only [ElemTy.bytes]; omega) h, ElemTy.trunc_u64]

theorem write_ssbo {c : Cells} {o : Nat} (h8 : o % 8 = 0) (h : o / 8 < c.length) (v : BitVec 64) :
    Mem.write (ssbo c) ⟨.storageBuffer, 0, o, .u64⟩ v = .ok (ssbo (c.set (o / 8) (some v))) := by
  have ho : o = ElemTy.u64.bytes * (o / 8) := by simp only [ElemTy.bytes]; omega
  rw [Mem.write_ofWords (p := ⟨.storageBuffer, 0, o, .u64⟩) (i := o / 8) (cells := c) v rfl ho h]
  show Res.ok [(Buffer.ofWords .storageBuffer 0 .u64 c).store o .u64 v] = _
  have := Buffer.store_ofWords (sc := .storageBuffer) (bi := 0) (ty := .u64) h v
  rw [← ho] at this
  rw [this]; rfl

theorem run1_sound {q : Nat → Bool} {prog : Prog} {b : Block Instr} {i : Instr} {σ σ' : LC} {d : Dyn}
    {pc : Nat} {prev : Id} {stack : List Frame} (hs : siteAt prog d.label pc = some (.instr b i))
    (h : run1 q σ i = some σ') (po : Nat) :
    ∃ po', LStep q prog (σ.th d pc prev stack po) σ.cells (σ'.th d (pc + 1) prev stack po') σ'.cells := by
  have site : ∀ rv m, laneExec prog .sc rv (σ.th d pc prev stack po) m =
      execInstr .sc rv (σ.th d pc prev stack po) m i := by
    intro rv m
    have hs' : siteAt prog (σ.th d pc prev stack po).dyn.label (σ.th d pc prev stack po).pc =
        some (.instr b i) := hs
    simp only [laneExec, hs']
  unfold run1 at h
  split at h
  · split at h
    · rename_i h1 h2
      split at h
      · rename_i h3
        cases h
        refine ⟨po, .pure fun rv m => ?_⟩
        rw [site]; simp only [execInstr, LC.get_th h1, LC.get_th h2, Res.ok_bind, Value.bin, h3]; rfl
      · cases h
    · cases h
  · split at h
    · rename_i h1
      split at h
      · rename_i h3
        cases h
        refine ⟨po, .pure fun rv m => ?_⟩
        rw [site]; simp only [execInstr, LC.get_th h1, Res.ok_bind, Value.un, h3]; rfl
      · cases h
    · cases h
  · split at h
    · rename_i c' v w h1 h2 h3
      cases h
      refine ⟨po, .pure fun rv m => ?_⟩
      rw [site]
      cases c' <;> simp only [execInstr, LC.getScalar_th h1, Res.ok_bind, Scalar.asBool, ite_true,
        Bool.false_eq_true, ite_false, LC.get_th h2, LC.get_th h3] <;> rfl
    · cases h
  · split at h
    · rename_i h1 h2
      cases h
      refine ⟨po, .pure fun rv m => ?_⟩
      rw [site]
      simp only [execInstr, LC.getScalar_th h1, LC.getScalar_th h2, Res.ok_bind, Scalar.asPtr,
        Scalar.asU32]; rfl
    · cases h
  · cases h
    refine ⟨po, .pure fun rv m => ?_⟩
    rw [site]
    simp only [execInstr, true_or, ite_true, LC.th, privFrom_length, varPtr, LC.bind, Thread.def_,
      privFrom_append, Nat.zero_add]; rfl
  · rename_i r ptr acc
    split at h
    · rename_i k h1
      split at h
      · rename_i v h2
        cases h
        refine ⟨po, .pure fun rv m => ?_⟩
        rw [site]
        have hr : Mem.read (privFrom 0 σ.vals) ⟨.function, k, 0, .u64⟩ = .ok v :=
          read_priv h2
        have hr' : loadCell .sc rv (σ.th d pc prev stack po) m ⟨.function, k, 0, .u64⟩ = .ok v := hr
        simp only [execInstr, LC.getScalar_th h1, Res.ok_bind, Scalar.asPtr, hr']; rfl
      · cases h
    · rename_i o h1
      split at h
      · rename_i hq
        split at h
        · rename_i v h2
          cases h
          refine ⟨po + 1, fun c ha rv => ?_⟩
          have hc : c[o / 8]? = some (some v) := by rw [ha.own _ hq.2, h2]
          have hr' : loadCell .sc rv (σ.th d pc prev stack po) (ssbo c)
              ⟨.storageBuffer, 0, o, .u64⟩ = .ok v := read_ssbo hq.1 hc
          refine ⟨(σ.bind r (.u64 v)).th d (pc + 1) prev stack po, c,
            [(.read ⟨.storageBuffer, 0, o⟩ 8 ⟨v⟩ acc.atomic, acc)], ?_, ?_, ?_, ha, .refl _ _⟩
          · rw [site]
            simp only [execInstr, LC.getScalar_th h1, Res.ok_bind, Scalar.asPtr, hr']
            rfl
          · rfl
          · intro e he
            obtain rfl := List.mem_singleton.mp he
            exact ⟨o / 8, hq.2, by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hq.1)], rfl⟩
        · cases h
      · cases h
    · cases h
  · rename_i ptr val acc
    split at h
    · rename_i k v h1 h2
      split at h
      · rename_i hk
        cases h
        refine ⟨po, .pure fun rv m => ?_⟩
        rw [site]
        have hr' : storeCell (σ.th d pc prev stack po) m ⟨.function, k, 0, .u64⟩ v =
            .ok (privFrom 0 (σ.vals.set k (some v)), m) := by
          show (do .ok (← Mem.write (privFrom 0 σ.vals) _ v, m) : Res (Mem × Mem)) = _
          rw [write_priv hk]; rfl
        simp only [execInstr, LC.getScalar_th h1, LC.getScalar_th h2, Res.ok_bind, Scalar.asPtr,
          Scalar.toCell, ite_true, hr']; rfl
      · cases h
    · rename_i o v h1 h2
      split at h
      · rename_i hq
        obtain ⟨h8, hq, hlt⟩ := hq
        cases h
        refine ⟨po + 1, fun c ha rv => ?_⟩
        have hr' : storeCell (σ.th d pc prev stack po) (ssbo c) ⟨.storageBuffer, 0, o, .u64⟩ v =
            .ok (privFrom 0 σ.vals, ssbo (c.set (o / 8) (some v))) := by
          show (do .ok (_, ← Mem.write (ssbo c) _ v) : Res (Mem × Mem)) = _
          rw [write_ssbo h8 (by rw [ha.len]; exact hlt)]
          rfl
        refine ⟨(σ.setCell (o / 8) v).th d (pc + 1) prev stack po, c.set (o / 8) (some v),
          [(.write ⟨.storageBuffer, 0, o⟩ 8 ⟨v⟩ acc.atomic, acc)],
          ?_, ?_, ?_, ⟨by simp [ha.len], fun i hi => ?_⟩, ⟨by simp, fun i hi => ?_⟩⟩
        · rw [site]
          simp only [execInstr, LC.getScalar_th h1, LC.getScalar_th h2, Res.ok_bind, Scalar.asPtr,
            Scalar.toCell, ite_true, hr']
          rfl
        · rfl
        · intro e he
          obtain rfl := List.mem_singleton.mp he
          exact ⟨o / 8, hq, by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)], rfl⟩
        · simp only [LC.cells_setCell, List.getElem?_set, ha.len, ha.own i hi]
        · rw [List.getElem?_set_ne]
          intro hi'; rw [hi', hi] at hq; cases hq
      · cases h
    · cases h
  · cases h

/-- Straight-line code found at consecutive positions of a block runs as `runL` says. -/
theorem runL_sound {q : Nat → Bool} {prog : Prog} {b : Block Instr} {d : Dyn} {prev : Id}
    {stack : List Frame} : ∀ (is : List Instr) {σ σ' : LC} (pc po : Nat),
    (∀ j i, is[j]? = some i → siteAt prog d.label (pc + j) = some (.instr b i)) →
    runL q σ is = some σ' →
    ∃ k po', Runs q prog k (σ.th d pc prev stack po) σ.cells
      (σ'.th d (pc + is.length) prev stack po') σ'.cells
  | [], σ, σ', pc, po, _, h => by
    simp only [runL, Option.some.injEq] at h; subst h; exact ⟨0, po, .refl _ _⟩
  | i :: is, σ, σ', pc, po, hs, h => by
    simp only [runL] at h
    split at h
    · rename_i σ₁ h1
      obtain ⟨po₁, hstep⟩ := run1_sound (prev := prev) (stack := stack) (hs 0 i rfl) h1 po
      obtain ⟨k, po', hr⟩ := runL_sound is (pc + 1) po₁ (prev := prev) (stack := stack)
        (fun j i' hj => by
          rw [Nat.add_right_comm]; exact hs (j + 1) i' (by simpa using hj)) h
      refine ⟨k + 1, po', .head rfl hstep ?_⟩
      rw [List.length_cons, show pc + (is.length + 1) = pc + 1 + is.length by omega]
      exact hr
    · cases h

/-! ## Labels and terminators -/

theorem advance_label (d : Dyn) (l : Id) (fs : List Frame) : (advance d l fs).1.label = l := by
  unfold advance
  split
  · rfl
  · split <;> rfl

theorem branchTo_label (d : Dyn) (cs : List Id) (m : MergeAnn) (fs : List Frame) (l : Id) :
    (branchTo d cs m fs l).1.label = l := by
  unfold branchTo
  cases h : reconverge l (openFrame d cs m fs) with
  | none => exact advance_label _ _ _
  | some r =>
    rcases (reconverge_spec h).1 with ⟨f, _, _, h'⟩ | ⟨f, _, it, _, h'⟩ <;>
      simp only [Option.getD_some, h', Dyn.label]

theorem step_label {q : Nat → Bool} {prog : Prog} {b : Block Instr} {d : Dyn} {prev : Id}
    {stack : List Frame} {σ : LC} {po : Nat} (hs : siteAt prog d.label 0 = some (.label b))
    (hp : b.phis = []) :
    LStep q prog (σ.th d 0 prev stack po) σ.cells (σ.th d 1 prev stack po) σ.cells := by
  refine .pure fun rv m => ?_
  have hs' : siteAt prog (σ.th d 0 prev stack po).dyn.label (σ.th d 0 prev stack po).pc =
      some (.label b) := hs
  simp only [laneExec, hs', hp, Thread.phis, Res.ok_bind, List.nil_append]
  rfl

theorem step_term {q : Nat → Bool} {prog : Prog} {b : Block Instr} {th th' : Thread} {c : Cells}
    (hs : siteAt prog th.dyn.label th.pc = some (.term b)) (h : execTerm th b = .ok th') :
    LStep q prog th c th' c := by
  refine .pure fun rv m => ?_
  unfold laneExec
  rw [hs]
  simp only [h, Res.ok_bind]

/-- Leaving a block by `OpBranch` or `OpBranchConditional`, the lane is at the target. -/
theorem goto_th (σ : LC) (d : Dyn) (pc : Nat) (prev : Id) (stack : List Frame) (po : Nat)
    (b : Block Instr) (l : Id) :
    ∃ d' stack', d'.label = l ∧
      (σ.th d pc prev stack po).goto b l = σ.th d' 0 b.label stack' po :=
  ⟨_, _, branchTo_label d _ b.merge stack l, rfl⟩

#leanspv_verify_axioms runL_sound

end LeanSpv.Simt
