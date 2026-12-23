import LeanSpv.Emit.Weld

/-!
# A welded kernel does what its program does (`LeanSpv.Emit.WeldSound`)
-/

namespace LeanSpv.Emit

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt
open LeanSpv.Lift (LiftedKernel)

/-! ## What the correspondence means -/

theorem _root_.LeanSpv.Core.IdMap.mem_of_ofList {α : Type} {l : List (Id × α)} {k : Id} {a : α}
    (h : (IdMap.ofList l).get? k = some a) : (k, a) ∈ l := by
  have key : ∀ (l : List (Id × α)) (m : IdMap α), (l.foldl (fun m p => m.insert p.1 p.2) m).get? k = some a →
      (k, a) ∈ l ∨ m.get? k = some a := by
    intro l
    induction l with
    | nil => exact fun _ h => .inr h
    | cons p l ih =>
      intro m h
      rcases ih _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [IdMap.get?_insert] at h
        split at h
        · rename_i hk; cases h; subst hk; exact .inl (List.mem_cons_self ..)
        · exact .inr h
  rcases key l {} h with h | h
  · exact h
  · simp at h

theorem lookup_mem {α : Type} {k : Id} {a : α} : ∀ {l : List (Id × α)}, l.lookup k = some a → (k, a) ∈ l
  | [], h => by cases h
  | (b, v) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; rw [beq_iff_eq] at hk; subst hk; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- A buffer whose number is `n` higher. -/
def shiftBuf (n : Nat) (b : Buffer) : Buffer := { b with binding := b.binding + n }

/-- A lane of the program and a lane of the kernel in corresponding states. -/
structure Sim (W : Weld) (entry : Id) (a b : Thread) : Prop where
  running : b.running = a.running
  calls   : a.calls = [] ∧ b.calls = []
  label   : W.lam.get? a.dyn.label = some b.dyn.label
  pos     : if a.dyn.label = entry then ∃ j, a.pc = W.nv + 1 + j ∧ b.pc = W.nt + 1 + j else b.pc = a.pc
  regs    : ∀ r v, a.regs.lookup r = some v → ∃ r', W.rho.get? r = some r' ∧ b.regs.lookup r' = some (shift W.nx v)
  priv    : ∃ X : Mem, b.priv = X ++ a.priv.map (shiftBuf W.nx) ∧ ∀ x ∈ X, x.binding < W.nx
  bases   : ∀ r ty, W.bases.lookup r = some ty → ∃ p, a.regs.lookup r = some (.scalar (.ptr p)) ∧ p.ty = ty

section
variable {n : Nat}

theorem shift_scalar {s : Scalar} (h : ∀ p, s ≠ .ptr p) : shift n (.scalar s) = .scalar s := by
  cases s <;> first | rfl | exact absurd rfl (h _)

theorem intBin_int {w : Nat} {mk : BitVec w → Scalar} (hm : ∀ x p, mk x ≠ .ptr p) {op : BinOp} {a b : BitVec w} {c : Scalar}
    (h : intBin mk op a b = .ok c) (p : Ptr) : c ≠ .ptr p := by
  unfold intBin at h
  cases op <;> simp only at h <;> (repeat' split at h) <;> cases h <;> first | exact hm _ _ | (intro e; cases e)

theorem shift_int {w : Nat} {mk : BitVec w → Scalar} (hm : ∀ x p, mk x ≠ .ptr p) {op : BinOp} {a : BitVec w} {b : Nat} {c : Scalar}
    (h : Simt.shift mk op a b = .ok c) (p : Ptr) : c ≠ .ptr p := by
  unfold Simt.shift at h
  split at h
  · cases h
  · split at h <;> cases h <;> exact hm _ _

theorem evalShift_ptr {op : BinOp} {a c : Scalar} {k : Nat} (h : evalShift op a k = .ok c) :
    (∀ p, a ≠ .ptr p) ∧ ∀ p, c ≠ .ptr p := by
  unfold evalShift at h
  split at h
  · exact ⟨fun _ e => (by cases e), shift_int (fun _ _ e => (by cases e)) h⟩
  · exact ⟨fun _ e => (by cases e), shift_int (fun _ _ e => (by cases e)) h⟩
  · exact ⟨fun _ e => (by cases e), shift_int (fun _ _ e => (by cases e)) h⟩
  · exact ⟨fun _ e => (by cases e), shift_int (fun _ _ e => (by cases e)) h⟩
  · cases h

theorem evalBin_ptr {op : BinOp} {a b c : Scalar} (h : evalBin op a b = .ok c) :
    (∀ p, a ≠ .ptr p) ∧ (∀ p, b ≠ .ptr p) ∧ ∀ p, c ≠ .ptr p := by
  have int : ∀ {w : Nat} {mk : BitVec w → Scalar} (_ : ∀ x p, mk x ≠ .ptr p) {x y : BitVec w},
      (if op.isShift = true then Simt.shift mk op x y.toNat else intBin mk op x y) = .ok c → ∀ p, c ≠ .ptr p := by
    intro w mk hm x y h
    split at h
    · exact shift_int hm h
    · exact intBin_int hm h
  unfold evalBin at h
  split at h
  · cases h
  · cases h
  · refine ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun p e => ?_⟩
    subst e; unfold boolBin at h; split at h <;> cases h
  · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), int (fun _ _ e => (by cases e)) h⟩
  · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), int (fun _ _ e => (by cases e)) h⟩
  · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), int (fun _ _ e => (by cases e)) h⟩
  · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), int (fun _ _ e => (by cases e)) h⟩
  all_goals first
    | (cases h; done)
    | (split at h
       · exact ⟨(evalShift_ptr h).1, fun _ e => (by cases e), (evalShift_ptr h).2⟩
       · cases h)

theorem evalUn_ptr {op : UnOp} {a c : Scalar} (h : evalUn op a = .ok c) : (∀ p, a ≠ .ptr p) ∧ ∀ p, c ≠ .ptr p := by
  refine ⟨fun p e => (by subst e; cases h), fun p e => ?_⟩
  subst e
  have conv : ∀ {w : Nat} {s : Bool} {x : BitVec w} {ty : ElemTy}, convertInt s x ty ≠ .ok (.ptr p) := by
    intro w s x ty h
    unfold convertInt at h
    split at h
    · cases h
    · cases ty <;> cases h
  unfold evalUn at h
  split at h
  · cases h
  all_goals first
    | (cases h; done)
    | (split at h <;> first | (cases h; done) | exact conv h)

theorem bin_shift {op : BinOp} {a b c : Value} (h : Value.bin op a b = .ok c) :
    Value.bin op (shift n a) (shift n b) = .ok (shift n c) := by
  cases a with
  | comp as => cases b with
    | comp bs =>
      simp only [Value.bin, Res.bind_eq_ok] at h
      obtain ⟨cs, h1, h2⟩ := h
      cases h2; simp only [shift, Value.bin, h1]; rfl
    | scalar b => cases h
  | scalar a => cases b with
    | comp bs => cases h
    | scalar b =>
      simp only [Value.bin, Res.bind_eq_ok] at h
      obtain ⟨c', h1, h2⟩ := h
      cases h2
      obtain ⟨p1, p2, p3⟩ := evalBin_ptr h1
      rw [shift_scalar p1, shift_scalar p2, shift_scalar p3]
      simp only [Value.bin, h1]; rfl

theorem un_shift {op : UnOp} {a c : Value} (h : Value.un op a = .ok c) : Value.un op (shift n a) = .ok (shift n c) := by
  cases a with
  | comp as =>
    simp only [Value.un, Res.bind_eq_ok] at h
    obtain ⟨cs, h1, h2⟩ := h
    cases h2; simp only [shift, Value.un, h1]; rfl
  | scalar a =>
    simp only [Value.un, Res.bind_eq_ok] at h
    obtain ⟨c', h1, h2⟩ := h
    cases h2
    obtain ⟨p1, p2⟩ := evalUn_ptr h1
    rw [shift_scalar p1, shift_scalar p2]
    simp only [Value.un, h1]; rfl

/-! ### The lane's own memory -/

theorem shiftPtr_priv (p : Ptr) : (shiftPtr n p).isPrivate = p.isPrivate := by
  unfold shiftPtr; split <;> rfl

theorem priv_find {p : Ptr} (hp : p.isPrivate = true) {X P : Mem} (hX : ∀ x ∈ X, x.binding < n) :
    Mem.at? (X ++ P.map (shiftBuf n)) (shiftPtr n p) = (Mem.at? P p).map (shiftBuf n) := by
  have h1 : (shiftPtr n p).isNull = false ∧ p.isNull = false := by
    simp only [Ptr.isPrivate, Bool.or_eq_true, beq_iff_eq] at hp
    unfold shiftPtr Ptr.isNull
    rcases hp with hp | hp <;> simp [Ptr.isPrivate, hp]
  have h2 : X.find? (Mem.isAt (shiftPtr n p)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := hX x hx
    simp only [Mem.isAt, shiftPtr, hp, ite_true, Bool.and_eq_true, beq_iff_eq, not_and]
    intro _; omega
  simp only [Mem.at?, h1, Bool.false_eq_true, ite_false, List.find?_append, h2, Option.none_or]
  induction P with
  | nil => rfl
  | cons b P ih =>
    have : Mem.isAt (shiftPtr n p) (shiftBuf n b) = Mem.isAt p b := by
      simp only [Mem.isAt, shiftBuf, shiftPtr, hp, ite_true]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff]
    simp only [List.map_cons, List.find?_cons, this]
    split
    · rfl
    · exact ih

theorem shiftPtr_offset (p : Ptr) : (shiftPtr n p).offset = p.offset ∧ (shiftPtr n p).ty = p.ty := by
  unfold shiftPtr; split <;> exact ⟨rfl, rfl⟩

theorem priv_resolve {p : Ptr} (hp : p.isPrivate = true) {X P : Mem} (hX : ∀ x ∈ X, x.binding < n) {b : Buffer}
    (h : Mem.resolve P p = .ok b) : Mem.resolve (X ++ P.map (shiftBuf n)) (shiftPtr n p) = .ok (shiftBuf n b) := by
  unfold Mem.resolve at h ⊢
  rw [priv_find hp hX, (shiftPtr_offset p).1, (shiftPtr_offset p).2]
  cases hb : Mem.at? P p with
  | none => rw [hb] at h; cases h
  | some c =>
    rw [hb] at h
    simp only [Option.map_some, shiftBuf] at h ⊢
    split at h
    · cases h
    · split at h
      · cases h; simp only [*, ite_true, ite_false]
      · cases h

theorem priv_read {p : Ptr} (hp : p.isPrivate = true) {X P : Mem} (hX : ∀ x ∈ X, x.binding < n) {v : BitVec 64}
    (h : Mem.read P p = .ok v) : Mem.read (X ++ P.map (shiftBuf n)) (shiftPtr n p) = .ok v := by
  simp only [Mem.read, Res.bind_eq_ok] at h
  obtain ⟨b, h1, h2⟩ := h
  simp only [Mem.read, priv_resolve hp hX h1, Res.ok_bind, (shiftPtr_offset p).1, (shiftPtr_offset p).2]
  exact h2

theorem priv_write {p : Ptr} (hp : p.isPrivate = true) {X P Q : Mem} (hX : ∀ x ∈ X, x.binding < n) {v : BitVec 64}
    (h : Mem.write P p v = .ok Q) :
    Mem.write (X ++ P.map (shiftBuf n)) (shiftPtr n p) v = .ok (X ++ Q.map (shiftBuf n)) := by
  simp only [Mem.write, Res.bind_eq_ok] at h
  obtain ⟨b, h1, h2⟩ := h
  split at h2
  · cases h2
  rename_i hr
  cases h2
  simp only [Mem.write, priv_resolve hp hX h1, Res.ok_bind, Mem.set, List.map_append, List.map_map]
  rw [ite_eq_right (show ¬ (shiftBuf n b).readOnly = true from hr)]
  have h1 : X.map (fun b => if Mem.isAt (shiftPtr n p) b = true then b.store p.offset p.ty v else b) = X := by
    refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id X)
    have := hX x hx
    have hne : Mem.isAt (shiftPtr n p) x = false := by
      simp only [Mem.isAt, shiftPtr, hp, ite_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      right; omega
    simp only [hne, Bool.false_eq_true, ite_false, id]
  simp only [(shiftPtr_offset p).1, (shiftPtr_offset p).2, h1]
  congr 2
  apply List.map_congr_left
  intro b _
  have : Mem.isAt (shiftPtr n p) (shiftBuf n b) = Mem.isAt p b := by
    simp only [Mem.isAt, shiftBuf, shiftPtr, hp, ite_true]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff]
  simp only [Function.comp, this]
  split <;> rfl

end

/-! ### One step -/

/-- What `Weld.ok` has checked, apart from the prologues. -/
structure Welded (W : Weld) (g prog : Prog) : Prop where
  inj : ∀ a a', W.rho.get? a = some a' → W.inv.get? a' = some a
  blocks : ∀ l b, g.block? l = some b → ∃ l' b', W.lam.get? l = some l' ∧ prog.block? l' = some b' ∧
    if l = g.entry then W.block g.entry W.nv W.nt b b' = true else W.block g.entry 0 0 b b' = true

namespace Sim

variable {W : Weld} {g prog : Prog} {e : Id} {a b : Thread}

theorem use (S : Sim W e a b) {r r' : Id} (h : W.use r r' = true) {v : Value} (hv : a.get r = .ok v) :
    b.get r' = .ok (shift W.nx v) := by
  unfold Thread.get at hv ⊢
  cases hl : a.regs.lookup r with
  | none => rw [hl] at hv; cases hv
  | some w =>
    rw [hl] at hv; cases hv
    obtain ⟨r₂, h1, h2⟩ := S.regs r _ hl
    rw [Weld.use, beq_iff_eq, h1, Option.some.injEq] at h
    subst h
    rw [h2]; rfl

theorem useS (S : Sim W e a b) {r r' : Id} (h : W.use r r' = true) {s : Scalar} (hv : a.getS r = .ok s) :
    ∃ s', b.getS r' = .ok s' ∧ Value.scalar s' = shift W.nx (.scalar s) := by
  simp only [Thread.getS, Res.bind_eq_ok] at hv
  obtain ⟨v, h1, h2⟩ := hv
  cases v with
  | comp => cases h2
  | scalar w =>
    cases h2
    have := S.use h h1
    cases s <;> exact ⟨_, by simp only [Thread.getS, this]; rfl, rfl⟩

/-- A scalar that is not a pointer has the same name and value on both sides. -/
theorem usePlain (S : Sim W e a b) {r r' : Id} (h : W.use r r' = true) {s : Scalar} (hv : a.getS r = .ok s)
    (hp : ∀ p, s ≠ .ptr p) : b.getS r' = .ok s := by
  obtain ⟨s', h1, h2⟩ := S.useS h hv
  rw [shift_scalar hp] at h2; cases h2; exact h1

theorem usePtr (S : Sim W e a b) {r r' : Id} (h : W.use r r' = true) {p : Ptr} (hv : a.getS r = .ok (.ptr p)) :
    b.getS r' = .ok (.ptr (shiftPtr W.nx p)) := by
  obtain ⟨s', h1, h2⟩ := S.useS h hv
  simp only [shift, Value.scalar.injEq] at h2; subst h2; exact h1

theorem next (S : Sim W e a b) :
    if a.dyn.label = e then ∃ j, a.pc + 1 = W.nv + 1 + j ∧ b.pc + 1 = W.nt + 1 + j else b.pc + 1 = a.pc + 1 := by
  have := S.pos
  split
  · rename_i he
    rw [ite_eq_left he] at this
    obtain ⟨j, h1, h2⟩ := this
    exact ⟨j + 1, by omega, by omega⟩
  · rename_i he
    rw [ite_eq_right he] at this; rw [this]

theorem bind (S : Sim W e a b) (hinj : ∀ a a', W.rho.get? a = some a' → W.inv.get? a' = some a) {r r' : Id}
    (h : W.def_ r r' = true) (v : Value) : Sim W e (a.def_ r v) (b.def_ r' (shift W.nx v)) := by
  simp only [Weld.def_, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  refine ⟨S.running, S.calls, S.label, S.next, fun q w hq => ?_, S.priv, fun q ty hq => ?_⟩
  · simp only [Thread.def_, List.lookup_cons] at hq ⊢
    split at hq
    · rename_i hqr
      rw [beq_iff_eq] at hqr; cases hq; subst hqr
      exact ⟨r', h.1, by simp⟩
    · rename_i hqr
      obtain ⟨q', h1, h2⟩ := S.regs q w hq
      refine ⟨q', h1, ?_⟩
      have hne : (q' == r') = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        have := (hinj _ _ h1).symm.trans (hinj _ _ h.1)
        simp only [Option.some.injEq] at this
        simp [this] at hqr
      rw [hne]; exact h2
  · obtain ⟨p, h1, h2⟩ := S.bases q ty hq
    refine ⟨p, ?_, h2⟩
    have hne : (q == r) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [h.2] at hq; cases hq
    simp only [Thread.def_, List.lookup_cons, hne]; exact h1

theorem load (S : Sim W e a b) {mode : MemMode} {rv : Oracle} {m : Mem} {p : Ptr} {v : BitVec 64}
    (h : loadCell mode rv a m p = .ok v) : loadCell mode rv b m (shiftPtr W.nx p) = .ok v := by
  unfold loadCell at h ⊢
  rw [shiftPtr_priv]
  split at h
  · rename_i hp
    obtain ⟨X, h1, h2⟩ := S.priv
    rw [ite_eq_left hp, h1]; exact priv_read hp h2 h
  · rename_i hp
    rw [ite_eq_right hp]
    have : shiftPtr W.nx p = p := by simp only [shiftPtr, hp, Bool.false_eq_true, ite_false]
    rw [this]; exact h

theorem store {X : Mem} (h1 : b.priv = X ++ a.priv.map (shiftBuf W.nx)) (h2 : ∀ x ∈ X, x.binding < W.nx) {m : Mem}
    {p : Ptr} {v : BitVec 64} {ms : Mem × Mem} (h : storeCell a m p v = .ok ms) :
    storeCell b m (shiftPtr W.nx p) v = .ok (X ++ ms.1.map (shiftBuf W.nx), ms.2) := by
  unfold storeCell at h ⊢
  rw [shiftPtr_priv]
  split at h
  · rename_i hp
    simp only [Res.bind_eq_ok] at h
    obtain ⟨P, h3, h4⟩ := h
    cases h4
    rw [ite_eq_left hp, h1, priv_write hp h2 h3]; rfl
  · rename_i hp
    simp only [Res.bind_eq_ok] at h
    obtain ⟨P, h3, h4⟩ := h
    cases h4
    have : shiftPtr W.nx p = p := by simp only [shiftPtr, hp, Bool.false_eq_true, ite_false]
    rw [ite_eq_right hp, this, h3, h1]; rfl

theorem events (n : Nat) (p : Ptr) (v : BitVec 64) (acc : Access) :
    readEvent (shiftPtr n p) v acc = readEvent p v acc ∧ writeEvent (shiftPtr n p) v acc = writeEvent p v acc := by
  unfold readEvent writeEvent
  rw [shiftPtr_priv]
  cases hp : p.isPrivate
  · have : shiftPtr n p = p := by simp only [shiftPtr, hp, Bool.false_eq_true, ite_false]
    rw [this]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The value bound last. -/
def _root_.LeanSpv.Simt.Thread.top (t : Thread) : Value := match t.regs with
  | (_, v) :: _ => v
  | [] => .scalar .poison

/-- Corresponding instructions do the same. The new state of the kernel's lane depends on that of the program's
lane only, not on how shared memory or the oracle led to it. -/
theorem instr (S : Sim W e a b) (hinj : ∀ a a', W.rho.get? a = some a' → W.inv.get? a' = some a) {x x' : Instr}
    (hx : W.instr x x' = true) : ∃ f : Thread → Thread, ∀ {mode : MemMode} {rv : Oracle} {m m' : Mem} {t : Thread}
      {ev : List Proto}, execInstr mode rv a m x = .ok (t, m', ev) →
      execInstr mode rv b m x' = .ok (f t, m', ev) ∧ Sim W e t (f t) := by
  unfold Weld.instr at hx
  split at hx
  · rename_i r o u v r' o' u' v'
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hx
    refine ⟨fun t => b.def_ r' (shift W.nx t.top), fun {mode rv m m' t ev} h => ?_⟩
    simp only [execInstr, Res.bind_eq_ok] at h
    obtain ⟨u, g1, v, g2, w, g3, g4⟩ := h
    cases g4
    exact ⟨by simp only [execInstr, S.use h1 g1, S.use h2 g2, Res.ok_bind, bin_shift g3]; rfl, S.bind hinj h3 w⟩
  · rename_i r o u r' o' u'
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨rfl, h1⟩, h3⟩ := hx
    refine ⟨fun t => b.def_ r' (shift W.nx t.top), fun {mode rv m m' t ev} h => ?_⟩
    simp only [execInstr, Res.bind_eq_ok] at h
    obtain ⟨u, g1, w, g3, g4⟩ := h
    cases g4
    exact ⟨by simp only [execInstr, S.use h1 g1, Res.ok_bind, un_shift g3]; rfl, S.bind hinj h3 w⟩
  · rename_i r c u v r' c' u' v'
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hx
    refine ⟨fun t => b.def_ r' (shift W.nx t.top), fun {mode rv m m' t ev} h => ?_⟩
    simp only [execInstr, Res.bind_eq_ok] at h
    obtain ⟨c, g0, c', g1, w, g2, g4⟩ := h
    cases g4
    have hc : ∀ p, c ≠ .ptr p := by rintro p rfl; cases g1
    refine ⟨?_, S.bind hinj h3 w⟩
    simp only [execInstr, S.usePlain h0 g0 hc, g1, Res.ok_bind]
    cases c' with
    | true => simp only [ite_true] at g2 ⊢; rw [S.use h1 g2]; rfl
    | false => simp only [Bool.false_eq_true, ite_false] at g2 ⊢; rw [S.use h2 g2]; rfl
  · rename_i r q x r' q' x'
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨rfl, h1⟩, h3⟩ := hx
    refine ⟨fun t => b.def_ r' (shift W.nx t.top), fun {mode rv m m' t ev} h => ?_⟩
    simp only [execInstr, Res.bind_eq_ok] at h
    obtain ⟨s, g1, p, g2, v, g3, g4⟩ := h
    cases g4
    cases s <;> cases g2
    refine ⟨?_, S.bind hinj h3 _⟩
    simp only [execInstr, S.usePtr h1 g1, Scalar.asPtr, Res.ok_bind, S.load g3, (events _ _ _ _).1, (shiftPtr_offset _).2]
    refine congrArg (fun v => Res.ok (Thread.def_ b r' v, m, _)) (Eq.symm (shift_scalar ?_))
    intro q; cases p.ty <;> exact fun e => by cases e
  · rename_i q u x q' u' x'
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨rfl, h1⟩, h3⟩ := hx
    obtain ⟨X, hX, hX'⟩ := S.priv
    refine ⟨fun t => { b with priv := X ++ t.priv.map (shiftBuf W.nx), pc := b.pc + 1 }, fun {mode rv m m' t ev} h => ?_⟩
    simp only [execInstr, Res.bind_eq_ok] at h
    obtain ⟨s, g1, p, g2, s', g3, v, g5, ms, g6, g4⟩ := h
    cases g4
    cases s <;> cases g2
    have hs : ∀ p, s' ≠ .ptr p := by rintro p rfl; cases g5
    have g7 := store hX hX' g6
    refine ⟨?_, S.running, S.calls, S.label, S.next, S.regs, ⟨X, rfl, hX'⟩, S.bases⟩
    simp only [execInstr, S.usePtr h1 g1, Scalar.asPtr, Res.ok_bind, S.usePlain h3 g3 hs, (shiftPtr_offset _).2, g5, g7,
      (events _ _ _ _).2]
  · rename_i r u v r' u' v' st
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ty, h4, h5⟩ := hx
    refine ⟨fun t => b.def_ r' (shift W.nx t.top), fun {mode rv m m' t ev} h => ?_⟩
    simp only [execInstr, Res.bind_eq_ok] at h
    obtain ⟨s, g1, p, g2, s', g3, v, g5, g4⟩ := h
    cases g4
    cases s <;> cases g2
    cases s' <;> cases g5
    obtain ⟨q, g6, g7⟩ := S.bases _ _ h4
    have hq : q = p := by
      simp only [Thread.getS, Thread.get, g6, Res.ofOption_some, Res.ok_bind, Value.asScalar, Res.ok.injEq,
        Scalar.ptr.injEq] at g1
      exact g1
    subst hq
    refine ⟨?_, S.bind hinj h3 _⟩
    simp only [execInstr, S.usePtr h1 g1, Scalar.asPtr, Res.ok_bind, Thread.chain, S.usePlain h2 g3 (fun p e => by cases e),
      Scalar.asElement_unsigned, Scalar.asIndex, Option.all_none, ite_true, Option.getD_none, shift, (shiftPtr_offset _).1, (shiftPtr_offset _).2,
      Nat.add_zero, g7, h5]
    refine congrArg (fun p => Res.ok (Thread.def_ b r' (.scalar (.ptr p)), m, [])) ?_
    unfold shiftPtr Ptr.isPrivate
    simp only [← g7]
    split <;> rfl
  · cases hx

/-- Corresponding cases of a switch. -/
theorem pick {d d' : Id} {f : UInt64 → Bool} (hd : W.target e d d' = true) : ∀ {cs cs' : List (UInt64 × Id)},
    allPairs (fun x y => x.1 == y.1 && W.target e x.2 y.2) cs cs' = true →
    W.target e (match cs.find? (f ·.1) with | some c => c.2 | none => d)
      (match cs'.find? (f ·.1) with | some c => c.2 | none => d') = true
  | [], [], _ => hd
  | x :: cs, y :: cs', h => by
    simp only [allPairs, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.find?_cons, ← h.1.1]
    cases f x.1
    · exact pick hd h.2
    · exact h.1.2
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Corresponding terminators go to corresponding blocks. -/
theorem term (S : Sim W g.entry a b) {B B' : Block Instr} (hx : W.term g.entry B.term B'.term = true) :
    ∃ f : Thread → Thread, ∀ {t : Thread}, execTerm a B = .ok t → execTerm b B' = .ok (f t) ∧ Sim W g.entry t (f t) := by
  refine ⟨fun t => if t.running = a.running ∧ B.term ≠ .return_ then b.goto B' ((W.lam.get? t.dyn.label).getD 0)
    else { b with running := false }, fun {t} h => ?_⟩
  have go : ∀ {l l' : Id}, W.target g.entry l l' = true → B.term ≠ .return_ →
      (if (a.goto B l).running = a.running ∧ B.term ≠ .return_ then
        b.goto B' ((W.lam.get? (a.goto B l).dyn.label).getD 0) else { b with running := false }) = b.goto B' l' ∧
      Sim W g.entry (a.goto B l) (b.goto B' l') := by
    intro l l' hl hne
    simp only [Weld.target, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hl
    have h1 : (a.goto B l).dyn.label = l := branchTo_label _ _ _ _ _
    have h2 : (b.goto B' l').dyn.label = l' := branchTo_label _ _ _ _ _
    refine ⟨by rw [ite_eq_left ⟨rfl, hne⟩, h1, hl.1]; rfl, S.running, S.calls, by rw [h1, h2]; exact hl.1, ?_, S.regs, S.priv, S.bases⟩
    rw [h1, ite_eq_right hl.2]; rfl
  have fin : ∀ {l l' : Id}, W.target g.entry l l' = true → B.term ≠ .return_ → t = a.goto B l →
      execTerm b B' = .ok (b.goto B' l') → execTerm b B' = .ok (if t.running = a.running ∧ B.term ≠ .return_ then
        b.goto B' ((W.lam.get? t.dyn.label).getD 0) else { b with running := false }) ∧ Sim W g.entry t
          (if t.running = a.running ∧ B.term ≠ .return_ then b.goto B' ((W.lam.get? t.dyn.label).getD 0)
            else { b with running := false }) := by
    intro l l' hl hne ht hb
    obtain ⟨h1, h2⟩ := go hl hne
    subst ht
    rw [h1]; exact ⟨hb, h2⟩
  unfold Weld.term at hx
  unfold execTerm at h
  split at hx
  · rename_i e1 e2
    rw [e1] at h; cases h
    exact fin hx (by rw [e1]; exact fun e => by cases e) rfl (by simp only [execTerm, e2])
  · rename_i c₁ t₁ f₁ c₂ t₂ f₂ e1 e2
    rw [e1] at h
    simp only [Bool.and_eq_true] at hx
    simp only [Res.bind_eq_ok] at h
    obtain ⟨c, g1, c', g2, g3⟩ := h
    cases g3
    have hc : ∀ p, c ≠ .ptr p := by rintro p rfl; cases g2
    have hne : B.term ≠ .return_ := by rw [e1]; exact fun e => by cases e
    have hb : ∀ {l' : Id}, l' = (if c' = true then t₂ else f₂) → execTerm b B' = .ok (b.goto B' l') := by
      rintro l' rfl
      simp only [execTerm, e2, S.usePlain hx.1.1 g1 hc, g2, Res.ok_bind]
    cases c'
    · exact fin hx.2 hne rfl (hb rfl)
    · exact fin hx.1.2 hne rfl (hb rfl)
  · rename_i s d cs s' d' cs' e1 e2
    rw [e1] at h
    simp only [Bool.and_eq_true] at hx
    simp only [Res.bind_eq_ok] at h
    obtain ⟨c, g1, f, g2, g3⟩ := h
    cases g3
    have hc : ∀ p, c ≠ .ptr p := by rintro p rfl; cases g2
    exact fin (pick hx.1.2 hx.2) (by rw [e1]; exact fun e => by cases e) rfl
      (by simp only [execTerm, e2, S.usePlain hx.1.1 g1 hc, g2, Res.ok_bind]; rfl)
  · rename_i e1 e2
    rw [e1] at h
    simp only [Thread.leave, S.calls.1] at h
    cases h
    simp only [e1, ne_eq, not_true_eq_false, and_false, ite_false]
    exact ⟨by simp only [execTerm, e2, Thread.leave, S.calls.2], rfl, ⟨rfl, S.calls.2⟩, S.label, S.pos, S.regs, S.priv, S.bases⟩
  · cases hx

/-- The lane of the kernel makes the same step as the lane of the program. Where it gets depends only on where
the program's lane gets. -/
def _root_.LeanSpv.Emit.Follows (W : Weld) (g prog : Prog) (a b : Thread) : Prop :=
  ∃ f : Thread → Thread, ∀ {mode : MemMode} {rv : Oracle} {m m' : Mem} {t : Thread} {ev : List Proto},
    laneExec g mode rv a m = .ok (t, m', ev) →
    laneExec prog mode rv b m = .ok (f t, m', ev) ∧ Sim W g.entry t (f t)

/-- **Corresponding lanes make corresponding steps**, with the same accesses to shared memory. -/
theorem step (H : Welded W g prog) (S : Sim W g.entry a b) : Follows W g prog a b := by
  unfold Follows laneExec
  cases hB : g.block? a.dyn.label with
  | none => exact ⟨id, fun h => by simp only [siteAt, hB] at h; cases h⟩
  | some B =>
  obtain ⟨l', B', h1, h2, h3⟩ := H.blocks _ _ hB
  have hl : l' = b.dyn.label := by rw [S.label] at h1; exact (Option.some.inj h1).symm
  subst hl
  have hpos := S.pos
  -- after the prologue
  have rest : ∀ (n n' j : Nat), W.block g.entry n n' B B' = true → a.pc = n + 1 + j → b.pc = n' + 1 + j →
      (∃ i i', siteAt g a.dyn.label a.pc = some (.instr B i) ∧ siteAt prog b.dyn.label b.pc = some (.instr B' i') ∧
        W.instr i i' = true) ∨
      (siteAt g a.dyn.label a.pc = some (.term B) ∧ siteAt prog b.dyn.label b.pc = some (.term B') ∧
        W.term g.entry B.term B'.term = true) ∨ siteAt g a.dyn.label a.pc = none := by
    intro n n' j hb ha hb'
    simp only [Weld.block, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, ht⟩, hn, hn'⟩, hi⟩ := hb
    obtain ⟨hlen, hget⟩ := allPairs_spec hi
    simp only [List.length_drop] at hlen
    simp only [List.getElem?_drop] at hget
    rw [ha, show n + 1 + j = n + j + 1 by omega, hb', show n' + 1 + j = n' + j + 1 by omega]
    simp only [siteAt, hB, h2]
    cases hx : B.body[n + j]? with
    | some x =>
      obtain ⟨x', hx', hm⟩ := hget j x hx
      exact .inl ⟨x, x', rfl, by rw [hx'], hm⟩
    | none =>
      by_cases he : n + j = B.body.length
      · have hx' : B'.body[n' + j]? = none := List.getElem?_eq_none (by omega)
        refine .inr (.inl ⟨by simp only [he, ite_true], ?_, ht⟩)
        rw [hx']; simp only [show n' + j = B'.body.length by omega, ite_true]
      · exact .inr (.inr (by simp only [he, ite_false]))
  have done : ((∃ i i', siteAt g a.dyn.label a.pc = some (.instr B i) ∧ siteAt prog b.dyn.label b.pc = some (.instr B' i') ∧
        W.instr i i' = true) ∨
      (siteAt g a.dyn.label a.pc = some (.term B) ∧ siteAt prog b.dyn.label b.pc = some (.term B') ∧
        W.term g.entry B.term B'.term = true) ∨ siteAt g a.dyn.label a.pc = none) → Follows W g prog a b := fun hs => by
    unfold Follows laneExec
    rcases hs with ⟨i, i', s1, s2, hm⟩ | ⟨s1, s2, hm⟩ | s1
    · obtain ⟨f, hf⟩ := S.instr H.inj hm
      refine ⟨f, fun h => ?_⟩
      rw [s1] at h; rw [s2]; exact hf h
    · obtain ⟨f, hf⟩ := S.term hm
      refine ⟨f, fun h => ?_⟩
      rw [s1] at h; rw [s2]
      simp only [Res.bind_eq_ok] at h
      obtain ⟨t₁, g1, g2⟩ := h
      cases g2
      obtain ⟨g3, g4⟩ := hf g1
      exact ⟨by simp only [g3, Res.ok_bind], g4⟩
    · exact ⟨id, fun h => by rw [s1] at h; cases h⟩
  by_cases he : a.dyn.label = g.entry
  · rw [ite_eq_left he] at h3 hpos
    obtain ⟨j, h4, h5⟩ := hpos
    exact done (rest _ _ j h3 h4 h5)
  · rw [ite_eq_right he] at h3 hpos
    cases hp : a.pc with
    | succ p => exact hp ▸ done (rest 0 0 p h3 (by omega) (by omega))
    | zero =>
      simp only [Weld.block, Bool.and_eq_true, List.isEmpty_iff] at h3
      have s1 : siteAt g a.dyn.label 0 = some (.label B) := by simp [siteAt, hB]
      have s2 : siteAt prog b.dyn.label b.pc = some (.label B') := by rw [hpos, hp]; simp [siteAt, h2]
      refine ⟨fun _ => { b with pc := b.pc + 1 }, fun h => ?_⟩
      rw [s1] at h
      rw [s2]
      simp only [h3.1.1.1.1.1, h3.1.1.1.1.2, Thread.phis, Res.ok_bind, List.nil_append] at h ⊢
      cases h
      exact ⟨rfl, S.running, S.calls, S.label, hp ▸ S.next, S.regs, S.priv, S.bases⟩

theorem bump (S : Sim W e a b) (ev : List Proto) : Sim W e (a.bump ev) (b.bump ev) :=
  ⟨S.running, S.calls, S.label, S.pos, S.regs, S.priv, S.bases⟩

end Sim

/-! ## Whole runs -/

variable {W : Weld} {g prog : Prog} {q : Nat → Bool}

theorem bump_po {prog : Prog} {mode : MemMode} {rv : Oracle} {a t : Thread} {m m' : Mem} {ev : List Proto}
    (h : laneExec prog mode rv a m = .ok (t, m', ev)) {c : Thread} (hb : t.bump ev = c) :
    t = { c with po := a.po } ∧ ev.length = c.po - a.po := by
  have := (Vulkan.laneExec_po h).1
  simp only at this
  subst hb
  refine ⟨?_, by simp only [Thread.bump, this]; omega⟩
  simp only [Thread.bump, ← this]

theorem Sim.lstep (H : Welded W g prog) {a b a₁ : Thread} (S : Sim W g.entry a b) {c c₁ : Cells}
    (h : LStep q g a c a₁ c₁) : ∃ b₁, LStep q prog b c b₁ c₁ ∧ Sim W g.entry a₁ b₁ := by
  obtain ⟨f, hf⟩ := S.step H
  obtain ⟨t₀, d₀, ev₀, h0, hb0, -⟩ := h c (.refl _ _) 0
  obtain ⟨e1, e2⟩ := bump_po h0 hb0
  refine ⟨(f t₀).bump ev₀, fun d hd rv => ?_, hb0 ▸ (hf h0).2.bump ev₀⟩
  obtain ⟨t, d', ev, h1, hb, h2, h3, h4⟩ := h d hd rv
  obtain ⟨e3, e4⟩ := bump_po h1 hb
  have ht : t = t₀ := e3.trans e1.symm
  refine ⟨f t₀, d', ev, ht ▸ (hf h1).1, ?_, h2, h3, h4⟩
  simp only [Thread.bump, e4, e2]

/-- A solo run of the program is a solo run of the kernel. -/
theorem Sim.runs (H : Welded W g prog) {k : Nat} {a F : Thread} {c G : Cells} (h : Simt.Runs q g k a c F G) :
    ∀ {b : Thread}, Sim W g.entry a b → ∃ F', Simt.Runs q prog k b c F' G ∧ F'.running = F.running := by
  induction h with
  | refl => intro b S; exact ⟨b, .refl _ _, S.running⟩
  | head hr hs _ ih =>
    intro b S
    obtain ⟨b₁, h1, S₁⟩ := S.lstep H hs
    obtain ⟨F', h2, h3⟩ := ih S₁
    exact ⟨F', .head (S.running.trans hr) h1 h2, h3⟩

theorem Sim.ends (H : Welded W g prog) {M : Mem} {a : Thread} (h : Ends q g M a) :
    ∀ {b : Thread}, Sim W g.entry a b → Ends q prog M b := by
  induction h with
  | stop hr => intro b S; exact .stop (S.running.trans hr)
  | step hr r h1 h2 _ ih =>
    intro b S
    obtain ⟨f, hf⟩ := S.step H
    exact .step (S.running.trans hr) (fun rv => (f (r rv).1, (r rv).2)) (fun rv => (hf (h1 rv)).1) h2
      fun rv => ih rv ((hf (h1 rv)).2.bump _)

theorem Quiet.runs {a b : Thread} (h : Quiet prog a b) (c : Cells) : ∃ k, Simt.Runs q prog k a c b c := by
  induction h with
  | refl => exact ⟨0, .refl _ _⟩
  | head h1 h2 _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .head h1 (.pure fun rv m => h2 _ rv m) hk⟩

theorem Quiet.ends {M : Mem} {a b : Thread} (h : Quiet prog a b) (hb : Ends q prog M b) : Ends q prog M a := by
  induction h with
  | refl => exact hb
  | head h1 h2 _ ih => exact .step h1 (fun _ => (_, M, [])) (fun rv => h2 _ rv M) (by simp) fun _ => ih hb

/-- After a quiet stretch, a run to the end goes on where that stretch ended. -/
theorem Quiet.rest_runs {a b : Thread} (h : Quiet prog a b) (hr : b.running = true) : ∀ {k : Nat} {c G : Cells} {F : Thread},
    Simt.Runs q prog k a c F G → F.running = false → ∃ k', Simt.Runs q prog k' b c F G := by
  induction h with
  | refl => intro k c G F h _; exact ⟨k, h⟩
  | @head a b e h1 h2 h3 ih =>
    intro k c G F h hF
    cases h with
    | refl => rw [h1] at hF; cases hF
    | @head _ _ th₁ _ _ c₁ _ _ hs hrest =>
      obtain ⟨t, d', ev, g1, g2, -, g3, -⟩ := hs c (.refl _ _) 0
      rw [h2] at g1
      simp only [Res.ok.injEq, Prod.mk.injEq] at g1
      obtain ⟨rfl, g4, rfl⟩ := g1
      obtain rfl : c = d' := ssbo_inj g4
      rw [Thread.bump_nil] at g2; subst g2
      obtain ⟨k', hk⟩ := ih hr hrest hF
      -- the memory agrees, so the rest of the run is the same
      cases hk with
      | refl => rw [hr] at hF; cases hF
      | head r1 r2 r3 => exact ⟨_, .head r1 (r2.of_agree g3) r3⟩

theorem Quiet.rest_ends {M : Mem} {a b : Thread} (h : Quiet prog a b) (hr : b.running = true) (he : Ends q prog M a) :
    Ends q prog M b := by
  induction h with
  | refl => exact he
  | head h1 h2 _ ih =>
    cases he with
    | stop h3 => rw [h1] at h3; cases h3
    | step _ r h3 _ h4 =>
      have := h3 0
      rw [h2] at this
      have e : r 0 = (_, M, []) := (Res.ok.inj this).symm
      have h5 := h4 0
      rw [e] at h5
      exact ih hr h5

/-! ## The prologues -/

/-- A lane of the program with interface `i` at the start, when its built-ins are `η`. -/
def sourceStart (i : Interface) (g : Prog) (η : Inputs) : Thread :=
  { dyn := .entry g.entry, regs := i.regs fun b => η (inputOf b).1 (inputOf b).2 }

/-- A lane of the kernel at the start. -/
def kernelStart (k : LiftedKernel) (η : Inputs) : Thread :=
  { dyn := .entry k.prog.entry
    regs := k.builtIns.map (fun r => (r.reg, .scalar (.u32 (η r.var r.comp)))) ++ k.consts }

theorem sourceStart_eq (i : Interface) (g : Prog) (η : Inputs) :
    sourceStart i g η = SState.th η ⟨sourceRegs i, []⟩ (.entry g.entry) 0 0 [] := by
  have : (i.regs fun b => η (inputOf b).1 (inputOf b).2) = (sourceRegs i).map fun (r, v) => (r, v.den η) := by
    simp only [Interface.regs, sourceRegs, List.map_map]
    apply List.map_congr_left
    rintro ⟨r, p⟩ -
    cases p <;> rfl
  simp only [sourceStart, SState.th, denFrom, this]

theorem symValue_den (η : Inputs) (v : Value) : (symValue v).den η = v := by
  cases v with
  | scalar => rfl
  | comp xs => simp only [symValue, Sym.den, List.map_map, Function.comp_def, SymS.den, List.map_id']

theorem kernelStart_eq (k : LiftedKernel) (η : Inputs) :
    kernelStart k η = SState.th η ⟨kernelRegs k, []⟩ (.entry k.prog.entry) 0 0 [] := by
  simp only [kernelStart, SState.th, denFrom, kernelRegs, List.map_append, List.map_map]
  congr 2
  exact ((List.map_congr_left fun x _ => by simp only [Function.comp, symValue_den]; rfl).trans (List.map_id _)).symm

theorem denFrom_shift (η : Inputs) (n : Nat) : ∀ (bs : List SBuf) (j : Nat),
    denFrom η (n + j) bs = (denFrom η j bs).map (shiftBuf n)
  | [], _ => rfl
  | b :: bs, j => by
    simp only [denFrom, List.map_cons, ← denFrom_shift η n bs (j + 1), SBuf.den, shiftBuf, Buffer.ofWords,
      Nat.add_comm n j, show n + (j + 1) = n + j + 1 from rfl]

theorem denFrom_binding (η : Inputs) : ∀ (bs : List SBuf) (j : Nat), ∀ x ∈ denFrom η j bs, x.binding < j + bs.length
  | [], _, _, h => by cases h
  | b :: bs, j, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [SBuf.den, Buffer.ofWords, List.length_cons]; omega
    · have := denFrom_binding η bs (j + 1) x h
      simp only [List.length_cons]; omega

theorem Weld.related_sim {s t : SState} (h : W.related s t = true) {e l : Id} (hl : W.lam.get? e = some l) (η : Inputs)
    {d : Dyn} (hd : d.label = l) (p p' : Id) (st st' : List Frame) :
    Sim W e (s.th η (.entry e) (W.nv + 1) p st) (t.th η d (W.nt + 1) p' st') := by
  simp only [Weld.related, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨rfl, ⟨rfl, rfl⟩, by rw [show (s.th η (.entry e) (W.nv + 1) p st).dyn.label = e from rfl, hl, ← hd]; rfl, ?_,
    fun r v hv => ?_, ?_, fun r ty hr => ?_⟩
  · rw [ite_eq_left (by rfl)]; exact ⟨0, rfl, rfl⟩
  · simp only [SState.th, lookup_den, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨w, h5, rfl⟩ := hv
    obtain ⟨r', h6, h7⟩ := h3 _ (lookup_mem h5)
    exact ⟨r', h6, _, h7, shiftSym_den _ _ _⟩
  · refine ⟨denFrom η 0 (t.bufs.take W.nx), ?_, fun x hx => ?_⟩
    · have := denFrom_append (η := η) (t.bufs.take W.nx) (t.bufs.drop W.nx) 0
      rw [List.take_append_drop, h2, List.length_take, Nat.min_eq_left h1, Nat.zero_add] at this
      simp only [SState.th, this]
      exact congrArg _ (denFrom_shift η W.nx s.bufs 0)
    · have := denFrom_binding η _ _ x hx
      simp only [List.length_take] at this; omega
  · have := h4 _ (lookup_mem hr)
    simp only at this
    split at this
    · rename_i p₀ hp
      rw [beq_iff_eq] at this
      exact ⟨p₀, by simp only [SState.th, lookup_den, hp]; rfl, this⟩
    · cases this

/-- From the label of a block through its first `n` instructions. -/
theorem enter {η : Inputs} {d : Dyn} {prev : Id} {stack : List Frame} {b : Block Instr} (hb : prog.block? d.label = some b)
    (hp : b.phis = []) {n : Nat} {S S' : SState} (h : symRun S (b.body.take n) = some S') :
    Quiet prog (S.th η d 0 prev stack) (S'.th η d (1 + (b.body.take n).length) prev stack) := by
  refine .head rfl (fun mode rv m => ?_) (symRun_quiet (b := b) _ 1 (fun j i hj => ?_) h)
  · have hs : siteAt prog (S.th η d 0 prev stack).dyn.label (S.th η d 0 prev stack).pc = some (.label b) := by
      show siteAt prog d.label 0 = _
      simp [siteAt, hb]
    simp only [laneExec, hs, hp, Thread.phis, Res.ok_bind, List.nil_append]
    rfl
  · have : b.body[j]? = some i := by
      rw [List.getElem?_take] at hj
      split at hj
      · exact hj
      · cases hj
    rw [Nat.add_comm]; simp [siteAt, hb, this]

/-- **What `Weld.ok` guarantees.** -/
theorem Weld.ok_sound {i : Interface} {k : LiftedKernel} (h : W.ok i g k = true) :
    Welded W g k.prog ∧ plainProg k.prog = true ∧
      ∀ η, ∃ a b, a.running = true ∧ Quiet g (sourceStart i g η) a ∧ Quiet k.prog (kernelStart k η) b ∧ Sim W g.entry a b := by
  simp only [Weld.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨fun a a' ha => ?_, fun l b hb => ?_⟩, h2, fun η => ?_⟩
  · rw [W.rho_eq] at ha
    simpa using List.all_eq_true.mp h1 _ (IdMap.mem_of_ofList ha)
  · have hm := List.mem_of_find?_eq_some hb
    have hl : b.label = l := by simpa using List.find?_some hb
    have := List.all_eq_true.mp h4 b hm
    rw [hl] at this
    split at this
    · cases this
    · rename_i l' h5
      split at this
      · cases this
      · rename_i b' h6
        refine ⟨l', b', h5, h6, ?_⟩
        split <;> rename_i he
        · rw [ite_eq_left he] at this; exact this
        · rw [ite_eq_right he] at this; exact this
  · split at h3
    · rename_i s t l hp
      rw [Bool.and_eq_true, beq_iff_eq] at h3
      simp only [prologues, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
      obtain ⟨b, g1, s', g2, b₀, g3, t₀, g4, hp⟩ := hp
      split at hp
      · rename_i l₀ g5 g6
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨b₁, g7, t', g8, rfl, rfl, rfl⟩ := hp
        have he : b.label = g.entry := by simpa using List.find?_some g1
        have hb := List.all_eq_true.mp h4 b (List.mem_of_find?_eq_some g1)
        simp only [he, h3.2, g7, ite_true] at hb
        simp only [Weld.block, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hb
        obtain ⟨⟨⟨⟨⟨f1, f2⟩, -⟩, -⟩, f3, f4⟩, -⟩ := hb
        have a1 := enter (η := η) (prev := 0) (stack := []) (d := .entry g.entry) g1 f1 (n := W.nv) g2
        have a2 := enter (η := η) (prev := 0) (stack := []) (d := .entry k.prog.entry) g3 g5 (n := b₀.body.length)
          (by rw [List.take_length]; exact g4)
        have a3 := fun p s => enter (η := η) (prev := p) (stack := s)
          (d := (branchTo (.entry k.prog.entry) (caseTargets b₀.term) b₀.merge [] l₀).1) (by rw [branchTo_label]; exact g7) f2 (n := W.nt) g8
        rw [List.length_take, Nat.min_eq_left f3, Nat.add_comm] at a1
        rw [List.length_take, Nat.min_self, Nat.add_comm] at a2
        simp only [List.length_take, Nat.min_eq_left f4, Nat.add_comm 1] at a3
        refine ⟨_, _, rfl, sourceStart_eq i g η ▸ a1, kernelStart_eq k η ▸ a2.trans (.head rfl (fun mode rv m => ?_)
          (a3 b₀.label (branchTo (.entry k.prog.entry) (caseTargets b₀.term) b₀.merge [] l₀).2)), W.related_sim h3.1 h3.2 η (branchTo_label _ _ _ _ _) _ _ _ _⟩
        have hs : siteAt k.prog (Dyn.entry k.prog.entry).label (b₀.body.length + 1) = some (.term b₀) := by
          show siteAt k.prog k.prog.entry _ = _
          simp [siteAt, g3]
        have hs' : siteAt k.prog (t₀.th η (.entry k.prog.entry) (b₀.body.length + 1) 0 []).dyn.label
          (t₀.th η (.entry k.prog.entry) (b₀.body.length + 1) 0 []).pc = some (.term b₀) := hs
        simp only [laneExec, hs', execTerm, g6, Res.ok_bind, Thread.goto]
        rfl
      · cases hp
    · cases h3

/-! ## The check as a whole -/

variable {i : Interface} {order : List (Block Instr)} {k : LiftedKernel}

/-- **A lane of a welded kernel that runs alone ends as the lane of the program does**, with the same memory. -/
theorem welded_finishes (h : welded order i g k = true) (η : Inputs) {c : Cells} {P : Cells → Prop}
    (hf : Finishes q g (sourceStart i g η) c P) : Finishes q k.prog (kernelStart k η) c P := by
  unfold welded at h
  split at h
  · obtain ⟨hw, -, hs⟩ := Weld.ok_sound h
    obtain ⟨a, b, ha, h1, h2, S⟩ := hs η
    obtain ⟨n, F, G, hr, hF, hP⟩ := hf
    obtain ⟨n', hr'⟩ := h1.rest_runs ha hr hF
    obtain ⟨F', h3, h4⟩ := Sim.runs hw hr' S
    obtain ⟨m, h5⟩ := h2.runs (q := q) c
    exact ⟨_, F', G, h5.trans h3, h4.trans hF, hP⟩
  · cases h

/-- **It ends whatever it loads**, if the lane of the program does. -/
theorem welded_ends (h : welded order i g k = true) (η : Inputs) {M : Mem}
    (he : Ends q g M (sourceStart i g η)) : Ends q k.prog M (kernelStart k η) := by
  unfold welded at h
  split at h
  · obtain ⟨hw, -, hs⟩ := Weld.ok_sound h
    obtain ⟨a, b, ha, h1, h2, S⟩ := hs η
    exact h2.ends (Sim.ends hw (h1.rest_ends ha he) S)
  · cases h

theorem welded_plain (h : welded order i g k = true) : plainProg k.prog = true := by
  unfold welded at h
  split at h
  · exact (Weld.ok_sound h).2.1
  · cases h

#leanspv_verify_axioms welded_finishes
#leanspv_verify_axioms welded_ends

end LeanSpv.Emit
