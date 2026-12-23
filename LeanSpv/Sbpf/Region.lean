import LeanSpv.Sbpf.Jump

/-!
# Statements that do what flat code does (`LeanSpv.Sbpf.Region`)

`Goes p S e E`: wherever the blocks of `S` are placed in a program, running them from a state is running the flat
program `p` from index `e`, up to a point `m` that satisfies `E`; or both runs end inside, in states that agree. There
is one lemma for each way to build a statement.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

/-- What a block program `q` needs to stand for `p`: the same window, and no free loops. -/
structure Stands (p : JumpProg) (q : SbpfCfgProg) : Prop where
  words    : p.window.memWords = q.memWords
  base     : p.window.memBase = q.memBase
  spill    : p.window.spillWords = q.spillWords
  progress : q.Progress

/-- Where a statement may end: at which index, and with what in the scratch register. -/
abbrev Ending := Nat → SbpfState → Prop

/-- At index `m`. -/
def At (m : Nat) : Ending := fun x _ => x = m

/-- At one of the indices `L`, which is in the scratch register. -/
def Dyn (L : List Nat) : Ending := fun x t => x ∈ L ∧ t.regs scratch = BitVec.ofNat 64 x

/-- The flat run from `e` and the block run from `l` go on together at `m` and `next`, or end and agree. -/
def Step (p : JumpProg) (q : SbpfCfgProg) (E : Ending) (strict : Bool) (e : Nat) (s : SbpfState) (l next : Id)
    (t : SbpfState) : Prop :=
  (∃ m s' t', E m t' ∧ s'.status = 0 ∧ Eqv s' t' ∧ p.final e s = p.final m s' ∧ q.final l t = q.final next t' ∧
    s'.cu.toNat ≤ s.cu.toNat ∧ (strict = true → s'.cu.toNat < s.cu.toNat)) ∨ Agree (p.final e s) (q.final l t)

structure Goes (p : JumpProg) (S : SbpfStmt) (e : Nat) (E : Ending) : Prop where
  run : ∀ {q : SbpfCfgProg}, Stands p q → ∀ {l next h n : Nat}, SbpfStmt.Placed q (S.blocks l next h n) → ∀ {s t : SbpfState},
    Eqv s t → s.status = 0 → Step p q E S.paid e s (lab l) (lab next) t

variable {p : JumpProg}

theorem sub_sub_ofNat (a : BitVec 64) (c : Nat) : a - 1 - BitVec.ofNat 64 c = a - BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
  omega

theorem toNat_sub_ofNat {a : BitVec 64} {c : Nat} (h : c ≤ a.toNat) : (a - BitVec.ofNat 64 c).toNat + c = a.toNat := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## Blocks -/

/-- The state after instructions `is` and `c` units. -/
def after (q : SbpfCfgProg) (is : List SbpfInsn) (c : Nat) (s : SbpfState) : SbpfState :=
  { is.foldl (stepInsn q) s with cu := s.cu - BitVec.ofNat 64 c }

theorem Eqv.foldl {q : SbpfCfgProg} : ∀ {is : List SbpfInsn} {s t : SbpfState}, Eqv s t → (∀ i ∈ is, i.user = true) →
    Eqv (is.foldl (stepInsn q) s) (is.foldl (stepInsn q) t)
  | [], _, _, h, _ => h
  | i :: is, _, _, h, hu => Eqv.foldl (is := is) (h.step (hu i (List.mem_cons_self ..))) fun j hj => hu j (List.mem_cons_of_mem _ hj)

/-- A block with enough units. -/
theorem runBody_paid {q : SbpfCfgProg} (hq : Stands p q) {b : SbpfBlock} {s t : SbpfState} (h : Eqv s t) (hs : s.status = 0)
    (hu : ∀ i ∈ b.body, i.user = true) (hc : b.cost ≤ s.cu.toNat) : Eqv (after p.window b.body b.cost s) (runBody q b t) := by
  have ht : t.status = 0 := h.status ▸ hs
  have e : charge b.cost t = { t with cu := t.cu - BitVec.ofNat 64 b.cost } := by
    simp [charge, ht, Nat.not_lt.mpr (h.cu ▸ hc)]
  rw [runBody, e, foldl_withCu, after, stepInsn_window hq.words hq.base hq.spill, h.cu]
  exact (h.foldl hu).withCu _

/-- A block without enough. -/
theorem runBody_broke {q : SbpfCfgProg} {b : SbpfBlock} {t : SbpfState} (ht : t.status = 0) (hc : t.cu.toNat < b.cost) :
    (runBody q b t).status = Status.outOfCu := by
  have e : charge b.cost t = { t with status := Status.outOfCu } := by simp [charge, ht, hc]
  rw [runBody, e, foldl_stopped (by simp [Status.outOfCu])]

theorem broke_agree {a b : SbpfState} (ha : a.status = Status.outOfCu) (hb : b.status = Status.outOfCu) : Agree a b :=
  ⟨ha.trans hb.symm, fun h => absurd ha h⟩

theorem final_stopped {q : SbpfCfgProg} (hq : q.Progress) {b : SbpfBlock} (hb : q.block? b.label = some b) {t : SbpfState}
    (h : (runBody q b t).status ≠ 0) : q.final b.label t = runBody q b t := by
  rw [SbpfCfgProg.final_block hq hb, ite_eq_left h]

/-! ## Straight code -/

/-- Instructions `is` at index `e` lead to index `m` and cost `c`. -/
structure Straight (p : JumpProg) (e : Nat) (is : List SbpfInsn) (c m : Nat) : Prop where
  user : ∀ i ∈ is, i.user = true
  paid : ∀ s : SbpfState, s.status = 0 → c ≤ s.cu.toNat → p.final e s =
    if (after p.window is c s).status ≠ 0 then after p.window is c s else p.final m (after p.window is c s)
  broke : ∀ s : SbpfState, s.status = 0 → s.cu.toNat < c → (p.final e s).status = Status.outOfCu

theorem Straight.nil (e : Nat) : Straight p e [] 0 e :=
  ⟨by simp, fun s hs _ => by
    have : after p.window [] 0 s = s := by simp [after]
    rw [this]; simp [hs], fun s _ h => absurd h (Nat.not_lt_zero _)⟩

/-- A jump in front. -/
theorem Straight.ja {e t c m : Nat} {mv is : List SbpfInsn} (he : p.code[e]? = some (.ja t mv))
    (hu : ∀ i ∈ mv, i.user = true ∧ i.faults = false) (h : Straight p t is c m) : Straight p e (mv ++ is) (c + 1) m := by
  have go : ∀ s : SbpfState, s.status = 0 → (mv.foldl (stepInsn p.window) s).status = 0 := fun s hs => by
    rw [foldl_nofault fun i hi => (hu i hi).2, hs]
  refine ⟨fun i hi => (List.mem_append.mp hi).elim (fun h => (hu i h).1) (h.user i), fun s hs hc => ?_, fun s hs hc => ?_⟩
  · have h0 : s.cu.toNat ≠ 0 := by omega
    have := JumpProg.pay h0
    have e2 : after p.window is c (mv.foldl (stepInsn p.window) { s with cu := s.cu - 1 }) = after p.window (mv ++ is) (c + 1) s := by
      simp only [after, foldl_withCu, List.foldl_append, sub_sub_ofNat]
    rw [JumpProg.final_step he hs h0]
    simp only
    rw [h.paid _ (go { s with cu := s.cu - 1 } hs) (by rw [foldl_cu]; show c ≤ (s.cu - 1).toNat; omega), e2]
  · by_cases h0 : s.cu.toNat = 0
    · rw [JumpProg.final_broke (Array.getElem?_eq_some_iff.mp he).1 hs h0]
    · have := JumpProg.pay h0
      rw [JumpProg.final_step he hs h0]
      exact h.broke _ (go { s with cu := s.cu - 1 } hs) (by rw [foldl_cu]; show (s.cu - 1).toNat < c; omega)

theorem Straight.exit {e : Nat} (he : p.code[e]? = some .exit) : Straight p e [] 1 p.code.size := by
  refine ⟨by simp, fun s hs hc => ?_, fun s hs hc => ?_⟩
  · rw [JumpProg.final_step he hs (by omega)]
    have : after p.window [] 1 s = { s with cu := s.cu - 1 } := rfl
    simp only [this, hs, ne_eq, not_true_eq_false, ite_false, JumpProg.final_end (Nat.le_refl _)]
  · rw [JumpProg.final_broke (Array.getElem?_eq_some_iff.mp he).1 hs (by omega)]

/-- The last instruction, which may fault. -/
theorem Straight.last {e : Nat} {i : SbpfInsn} (he : p.code[e]? = some (.insn i)) (hu : i.user = true) :
    Straight p e [i] 1 (e + 1) := by
  refine ⟨by simpa using hu, fun s hs hc => ?_, fun s hs hc => ?_⟩
  · rw [JumpProg.final_step he hs (by omega)]
    have : after p.window [i] 1 s = stepInsn p.window { s with cu := s.cu - 1 } i := by rw [stepInsn_withCu]; rfl
    simp only [this]
  · rw [JumpProg.final_broke (Array.getElem?_eq_some_iff.mp he).1 hs (by omega)]

/-- An instruction that cannot fault, in front. -/
theorem Straight.cons {e c m : Nat} {i : SbpfInsn} {is : List SbpfInsn} (he : p.code[e]? = some (.insn i)) (hu : i.user = true)
    (hf : i.faults = false) (h : Straight p (e + 1) is c m) : Straight p e (i :: is) (c + 1) m := by
  have go : ∀ s : SbpfState, s.status = 0 → (stepInsn p.window s i).status = 0 := fun s hs => by rw [stepInsn_nofault hf, hs]
  refine ⟨fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hu) (h.user j), fun s hs hc => ?_, fun s hs hc => ?_⟩
  · have h0 : s.cu.toNat ≠ 0 := by omega
    have := JumpProg.pay h0
    have e2 : after p.window is c (stepInsn p.window { s with cu := s.cu - 1 } i) = after p.window (i :: is) (c + 1) s := by
      simp only [after, stepInsn_withCu, foldl_withCu, List.foldl_cons, sub_sub_ofNat]
    rw [JumpProg.final_step he hs h0]
    simp only [go { s with cu := s.cu - 1 } hs, ne_eq, not_true_eq_false, ite_false]
    rw [h.paid (stepInsn p.window { s with cu := s.cu - 1 } i) (go _ hs) (by rw [stepInsn_cu]; show c ≤ (s.cu - 1).toNat; omega), e2]
  · by_cases h0 : s.cu.toNat = 0
    · rw [JumpProg.final_broke (Array.getElem?_eq_some_iff.mp he).1 hs h0]
    · have := JumpProg.pay h0
      rw [JumpProg.final_step he hs h0]
      simp only [go { s with cu := s.cu - 1 } hs, ne_eq, not_true_eq_false, ite_false]
      exact h.broke (stepInsn p.window { s with cu := s.cu - 1 } i) (go _ hs) (by rw [stepInsn_cu]; show (s.cu - 1).toNat < c; omega)

theorem Goes.code {e c m : Nat} {is : List SbpfInsn} (h : Straight p e is c m) : Goes p (.code is c) e (At m) := by
  constructor
  intro q hq l next h' n hp s t hst hs
  have hb := hp _ (List.mem_singleton_self _)
  generalize hB : ({ label := lab l, body := is, term := .jmp (lab next), cost := c, hops := (SbpfStmt.code is c).hops h' } : SbpfBlock) = b at hb
  have e1 : b.label = lab l := by rw [← hB]
  have e2 : b.body = is := by rw [← hB]
  have e3 : b.cost = c := by rw [← hB]
  have e4 : b.term = .jmp (lab next) := by rw [← hB]
  have ht : t.status = 0 := hst.status ▸ hs
  by_cases hc : c ≤ s.cu.toNat
  · have hr := runBody_paid hq (b := b) hst hs (by rw [e2]; exact h.user) (by rw [e3]; exact hc)
    rw [e2, e3] at hr
    by_cases h0 : (after p.window is c s).status = 0
    · refine .inl ⟨m, _, _, rfl, h0, hr, ?_, ?_, ?_, fun hpaid => ?_⟩
      · rw [h.paid s hs hc]; simp only [h0, ne_eq, not_true_eq_false, ite_false]
      · rw [← e1, SbpfCfgProg.final_block hq.progress hb, e4]
        simp only [← hr.status, h0, SbpfTerm.next, ne_eq, not_true_eq_false, ite_false]
      · have := toNat_sub_ofNat hc; simp only [after]; omega
      · have := toNat_sub_ofNat hc
        have : c ≠ 0 := by simpa [SbpfStmt.paid] using hpaid
        simp only [after]; omega
    · right
      rw [h.paid s hs hc, ite_eq_left h0, ← e1, final_stopped hq.progress hb (hr.status ▸ h0)]
      exact hr.agree
  · right
    have hb2 := runBody_broke (q := q) (b := b) ht (by rw [e3, ← hst.cu]; omega)
    refine broke_agree (h.broke s hs (by omega)) ?_
    rw [← e1, final_stopped hq.progress hb (by rw [hb2]; decide)]; exact hb2

/-- Nothing. -/
theorem Goes.skip (e : Nat) : Goes p (.code [] 0) e (At e) := Goes.code (.nil e)

theorem Goes.mono {S : SbpfStmt} {e : Nat} {E F : Ending} (h : Goes p S e E) (hE : ∀ m t, E m t → F m t) : Goes p S e F := by
  constructor
  intro q hq l next h' n hp s t hst hs
  exact (h.run hq hp hst hs).imp_left fun ⟨m, s', t', h1, h2⟩ => ⟨m, s', t', hE _ _ h1, h2⟩

theorem Goes.seq {a b : SbpfStmt} {e m : Nat} {E : Ending} (ha : Goes p a e (At m)) (hb : Goes p b m E) :
    Goes p (.seq a b) e E := by
  constructor
  intro q hq l next h n hp s t hst hs
  simp only [SbpfStmt.blocks] at hp
  rcases ha.run hq (fun x hx => hp x (List.mem_append_left _ hx)) hst hs with ⟨m', s₁, t₁, rfl, h2, h3, h4, h5, h6, h7⟩ | h1
  · rcases hb.run hq (fun x hx => hp x (List.mem_append_right _ hx)) h3 h2 with ⟨m, s₂, t₂, k1, k2, k3, k4, k5, k6, k7⟩ | k1
    · refine .inl ⟨m, s₂, t₂, k1, k2, k3, h4.trans k4, h5.trans k5, by omega, fun hs => ?_⟩
      simp only [SbpfStmt.paid, Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · have := h7 hs; omega
      · have := k7 hs; omega
    · right; rw [h4, h5]; exact k1
  · exact .inr h1

/-- Put the index in the scratch register. -/
def setPc (m : Nat) : SbpfStmt := .code [.lddw scratch (BitVec.ofNat 64 m)] 0

theorem Goes.setPc {e m : Nat} (hm : ∀ s, s.status = 0 → p.final e s = p.final m s) : Goes p (setPc m) e (Dyn [m]) := by
  constructor
  intro q hq l next h n hp s t hst hs
  have ht : t.status = 0 := hst.status ▸ hs
  have hb := hp _ (List.mem_singleton_self _)
  have hr : ∀ b : SbpfBlock, b.body = [.lddw scratch (BitVec.ofNat 64 m)] → b.cost = 0 →
      runBody q b t = t.setReg scratch (BitVec.ofNat 64 m) := by
    intro b h1 h2
    obtain ⟨_, _, _, st⟩ := t
    simp only at ht; subst ht
    simp [runBody, h1, h2, charge, stepInsn]
  refine .inl ⟨m, s, t.setReg scratch (BitVec.ofNat 64 m), ⟨List.mem_singleton_self _, ?_⟩, hs, ?_, hm s hs, ?_, Nat.le_refl _, fun h => by simp [Sbpf.setPc, SbpfStmt.paid] at h⟩
  · simp [SbpfState.setReg]
  · exact ⟨fun r hr => by simp only [SbpfState.setReg, hr, ite_false]; exact hst.regs r hr, hst.mem, hst.cu, hst.status⟩
  · refine (SbpfCfgProg.final_block hq.progress hb t).trans ?_
    rw [hr _ rfl rfl]
    simp only [SbpfState.setReg, ht, SbpfTerm.next, ne_eq, not_true_eq_false, ite_false]

/-! ## Guards -/

def SbpfGuard.holds (g : SbpfGuard) (s : SbpfState) : Bool := evalCond g.cond (s.regs g.dst) (g.src.val s) == g.taken

/-- The guard is at index `e`; it leads to `y` if it holds and to `n` if not. -/
structure Guarded (p : JumpProg) (e : Nat) (g : SbpfGuard) (y n : Nat) : Prop where
  user : (∀ i ∈ g.pre, i.user = true) ∧ g.dst ≠ scratch ∧ g.src.user = true
  cost : g.cost ≠ 0
  paid : ∀ s : SbpfState, s.status = 0 → g.cost ≤ s.cu.toNat → (after p.window g.pre g.cost s).status = 0 ∧
    p.final e s = p.final (if g.holds (after p.window g.pre g.cost s) then y else n) (after p.window g.pre g.cost s)
  broke : ∀ s : SbpfState, s.status = 0 → s.cu.toNat < g.cost → (p.final e s).status = Status.outOfCu

theorem guard_next (g : SbpfGuard) (a b : Nat) (s : SbpfState) : (g.term a b).next s = some (lab (if g.holds s then a else b)) := by
  unfold SbpfGuard.term SbpfGuard.holds
  cases g.taken <;> cases h : evalCond g.cond (s.regs g.dst) (g.src.val s) <;> simp [SbpfTerm.next, h]

theorem Guarded.flip {e y n : Nat} {g : SbpfGuard} (h : Guarded p e g y n) : Guarded p e { g with taken := !g.taken } n y := by
  refine ⟨h.user, h.cost, fun s hs hc => ?_, h.broke⟩
  obtain ⟨h1, h2⟩ := h.paid s hs hc
  have e : ∀ x, ({ g with taken := !g.taken } : SbpfGuard).holds x = !g.holds x := by
    intro x
    unfold SbpfGuard.holds
    show (evalCond g.cond (x.regs g.dst) (g.src.val x) == !g.taken) = _
    cases evalCond g.cond (x.regs g.dst) (g.src.val x) <;> cases g.taken <;> rfl
  refine ⟨h1, h2.trans ?_⟩
  show _ = p.final (if ({ g with taken := !g.taken } : SbpfGuard).holds (after p.window g.pre g.cost s) then n else y) _
  rw [e]
  cases g.holds (after p.window g.pre g.cost s) <;> rfl

theorem holds_eqv {g : SbpfGuard} {s t : SbpfState} (h : Eqv s t) (h1 : g.dst ≠ scratch) (h2 : g.src.user = true) :
    g.holds s = g.holds t := by simp only [SbpfGuard.holds, h.regs _ h1, h.src h2]

/-- A block that ends with the guard. -/
theorem Guarded.block {e y n : Nat} {g : SbpfGuard} (h : Guarded p e g y n) {q : SbpfCfgProg} (hq : Stands p q) {b : SbpfBlock}
    (hb : q.block? b.label = some b) (h1 : b.body = g.pre) (h2 : b.cost = g.cost) {u v : Nat} (h3 : b.term = g.term u v)
    {s t : SbpfState} (hst : Eqv s t) (hs : s.status = 0) :
    (∃ s' t', s'.status = 0 ∧ Eqv s' t' ∧ s'.cu.toNat < s.cu.toNat ∧
      ((p.final e s = p.final y s' ∧ q.final b.label t = q.final (lab u) t') ∨
        (p.final e s = p.final n s' ∧ q.final b.label t = q.final (lab v) t'))) ∨ Agree (p.final e s) (q.final b.label t) := by
  have ht : t.status = 0 := hst.status ▸ hs
  by_cases hc : g.cost ≤ s.cu.toNat
  · have hr := runBody_paid hq (b := b) hst hs (by rw [h1]; exact h.user.1) (by rw [h2]; exact hc)
    rw [h1, h2] at hr
    obtain ⟨h4, h5⟩ := h.paid s hs hc
    have h6 : q.final b.label t = q.final (lab (if g.holds (after p.window g.pre g.cost s) then u else v)) (runBody q b t) := by
      rw [SbpfCfgProg.final_block hq.progress hb, h3, guard_next, ← holds_eqv hr h.user.2.1 h.user.2.2]
      simp only [← hr.status, h4, ne_eq, not_true_eq_false, ite_false]
    refine .inl ⟨_, _, h4, hr, ?_, ?_⟩
    · have := toNat_sub_ofNat hc; have := h.cost; simp only [after]; omega
    · cases hh : g.holds (after p.window g.pre g.cost s) <;> rw [hh] at h5 h6
      · exact .inr ⟨h5, h6⟩
      · exact .inl ⟨h5, h6⟩
  · right
    have hb2 := runBody_broke (q := q) (b := b) ht (by rw [h2, ← hst.cu]; omega)
    refine broke_agree (h.broke s hs (by omega)) ?_
    rw [final_stopped hq.progress hb (by rw [hb2]; decide)]; exact hb2

theorem Straight.guard {e c j tgt : Nat} {is : List SbpfInsn} (h : Straight p e is c j) (hf : ∀ i ∈ is, i.faults = false)
    {cd : SbpfCond} {d : SbpfReg} {src : SbpfSrc} (hj : p.code[j]? = some (.jcc cd d src tgt)) (hd : d ≠ scratch) (hs : src.user = true) :
    Guarded p e { pre := is, cond := cd, dst := d, src, cost := c + 1 } tgt (j + 1) := by
  have run : ∀ {s : SbpfState}, s.status = 0 → ∀ c, (after p.window is c s).status = 0 := by
    intro s hs c
    have : ∀ (is : List SbpfInsn) (s : SbpfState), (∀ i ∈ is, i.faults = false) → s.status = 0 →
        (is.foldl (stepInsn p.window) s).status = 0 := by
      intro is
      induction is with
      | nil => intro s _ h; exact h
      | cons i is ih =>
        intro s hf h
        exact ih _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)) (by rw [stepInsn_nofault (hf i (List.mem_cons_self ..)), h])
    exact this is s hf hs
  refine ⟨⟨h.user, hd, hs⟩, Nat.succ_ne_zero _, fun s hs hc => ⟨run hs _, ?_⟩, fun s hs hc => ?_⟩
  · simp only at hc
    rw [h.paid s hs (by omega)]
    simp only [run hs c, ne_eq, not_true_eq_false, ite_false]
    have h1 := toNat_sub_ofNat (a := s.cu) (c := c) (by omega)
    rw [JumpProg.final_step hj (run hs c) (by simp only [after]; omega)]
    have e1 : ({ after p.window is c s with cu := (after p.window is c s).cu - 1 } : SbpfState) = after p.window is (c + 1) s := by
      simp only [after]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have := s.cu.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
      omega
    have e2 : ∀ src : SbpfSrc, src.val (after p.window is c s) = src.val (after p.window is (c + 1) s) := fun src => by cases src <;> rfl
    simp only [e1, e2, SbpfGuard.holds, beq_true]
    rfl
  · simp only at hc
    by_cases h0 : s.cu.toNat < c
    · exact h.broke s hs h0
    · rw [h.paid s hs (by omega)]
      simp only [run hs c, ne_eq, not_true_eq_false, ite_false]
      have h1 := toNat_sub_ofNat (a := s.cu) (c := c) (by omega)
      rw [JumpProg.final_broke (Array.getElem?_eq_some_iff.mp hj).1 (run hs c) (by simp only [after]; omega)]

/-! ## Conditionals and loops -/

/-- After the parts of a construct, its free merge block. -/
theorem Step.merge {q : SbpfCfgProg} (hq : Stands p q) {E : Ending} {st st' : Bool} {e : Nat} {s t : SbpfState} {l next : Id}
    {b : SbpfBlock} (hb : q.block? b.label = some b) (h0 : b.cost = 0) (hi : b.body = []) (ht : b.term = .jmp next)
    (h : Step p q E st e s l b.label t) (hst : st' = true → st = true) : Step p q E st' e s l next t := by
  rcases h with ⟨m, s', t', h1, h2, h3, h4, h5, h6, h7⟩ | h
  · exact .inl ⟨m, s', t', h1, h2, h3, h4, h5.trans (SbpfCfgProg.final_free hq.progress hb h0 hi ht (h3.status ▸ h2)), h6, fun h => h7 (hst h)⟩
  · exact .inr h

/-- What comes after a first part that both runs have done. -/
theorem Step.before {q : SbpfCfgProg} {E : Ending} {st st' : Bool} {e e' : Nat} {s s' t t' : SbpfState} {l l' next : Id}
    (h : Step p q E st e' s' l' next t') (h1 : p.final e s = p.final e' s') (h2 : q.final l t = q.final l' t')
    (h3 : s'.cu.toNat ≤ s.cu.toNat) (h4 : st' = true → s'.cu.toNat < s.cu.toNat ∨ st = true) : Step p q E st' e s l next t := by
  rcases h with ⟨m, s₂, t₂, k1, k2, k3, k4, k5, k6, k7⟩ | h
  · refine .inl ⟨m, s₂, t₂, k1, k2, k3, h1.trans k4, h2.trans k5, by omega, fun h => ?_⟩
    rcases h4 h with h | h
    · omega
    · have := k7 h; omega
  · right; rw [h1, h2]; exact h

theorem Goes.ite {e y n : Nat} {g : SbpfGuard} {a b : SbpfStmt} {E : Ending} (hg : Guarded p e g y n) (ha : Goes p a y E)
    (hb : Goes p b n E) : Goes p (.ite g a b) e E := by
  constructor
  intro q hq l next h k hp s t hst hs
  simp only [SbpfStmt.blocks] at hp
  have hm := hp { label := lab (k + 2), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp)
  have pa : SbpfStmt.Placed q (a.blocks k (k + 2) (h + 1) (k + 3)) := fun x hx => hp x (by simp [hx])
  have pb : SbpfStmt.Placed q (b.blocks (k + 1) (k + 2) (h + 1) (k + 3 + a.size)) := fun x hx => hp x (by simp [hx])
  rcases hg.block hq (hp _ (List.mem_cons_self ..)) rfl rfl rfl hst hs with ⟨s', t', h1, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ | h1
  · exact ((ha.run hq pa h2 h1).merge hq hm rfl rfl rfl id).before h4 h5 (by omega) fun _ => .inl h3
  · exact ((hb.run hq pb h2 h1).merge hq hm rfl rfl rfl id).before h4 h5 (by omega) fun _ => .inl h3
  · exact .inr h1

theorem Goes.loop {e y n : Nat} {g : SbpfGuard} {b : SbpfStmt} (hg : Guarded p e g y n) (hb : Goes p b y (At e)) :
    Goes p (.loop g b) e (At n) := by
  constructor
  intro q hq l next h k hp s t hst hs
  simp only [SbpfStmt.blocks] at hp
  generalize (if g.cost = 0 then max (b.hops 0) (h + 1) + 1 else 0) = top at hp
  have pb : SbpfStmt.Placed q (b.blocks (k + 1) (k + 2) (top + 1) (k + 4)) := fun x hx => hp x (by simp [hx])
  have h1 := hp { label := lab l, term := .jmp (lab k), cost := 0, hops := top + 1 } (by simp)
  have h2 := hp { label := lab k, merge := .loopMerge (lab (k + 3)) (lab (k + 2)), body := g.pre, term := g.term (k + 1) (k + 3), cost := g.cost, hops := top } (by simp)
  have h3 := hp { label := lab (k + 2), term := .jmp (lab k), cost := 0, hops := top + 1 } (by simp)
  have h4 := hp { label := lab (k + 3), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp)
  have key : ∀ N, ∀ s t : SbpfState, s.cu.toNat < N → Eqv s t → s.status = 0 → Step p q (At n) true e s (lab k) (lab next) t := by
    intro N
    induction N with
    | zero => intro s t h; omega
    | succ N ih =>
      intro s t hN hst hs
      rcases hg.block hq h2 rfl rfl rfl hst hs with ⟨s', t', g1, g2, g3, ⟨g4, g5⟩ | ⟨g4, g5⟩⟩ | g1
      · rcases hb.run hq pb g2 g1 with ⟨m, s₂, t₂, rfl, k2, k3, k4, k5, k6, -⟩ | k1
        · exact (ih s₂ t₂ (by omega) k3 k2).before (g4.trans k4)
            ((g5.trans k5).trans (SbpfCfgProg.final_free hq.progress h3 rfl rfl rfl (k3.status ▸ k2))) (by omega) fun _ => .inr rfl
        · right; rw [g4]; exact (show q.final (lab k) t = _ from g5) ▸ k1
      · refine .inl ⟨n, s', t', rfl, g1, g2, g4, ?_, by omega, fun _ => g3⟩
        exact (show q.final (lab k) t = _ from g5).trans (SbpfCfgProg.final_free hq.progress h4 rfl rfl rfl (g2.status ▸ g1))
      · exact .inr g1
  exact (key _ s t (Nat.lt_succ_self _) hst hs).before rfl
    (SbpfCfgProg.final_free hq.progress h1 rfl rfl rfl (hst.status ▸ hs)) (Nat.le_refl _) fun _ => .inr rfl

/-- The body goes from `e` to the guard at `m`, which leads back to `e` if it holds. -/
theorem Goes.doWhile {e m n : Nat} {g : SbpfGuard} {b : SbpfStmt} (hb : Goes p b e (At m)) (hg : Guarded p m g e n) :
    Goes p (.doWhile b g) e (At n) := by
  constructor
  intro q hq l next h k hp s t hst hs
  simp only [SbpfStmt.blocks] at hp
  have pb : SbpfStmt.Placed q (b.blocks (k + 1) (k + 2) 0 (k + 4)) := fun x hx => hp x (by simp [hx])
  have h1 := hp { label := lab l, term := .jmp (lab k), cost := 0, hops := b.hops 0 + 2 } (by simp)
  have h2 := hp { label := lab k, merge := .loopMerge (lab (k + 3)) (lab (k + 2)), term := .jmp (lab (k + 1)), cost := 0, hops := b.hops 0 + 1 } (by simp)
  have h3 := hp { label := lab (k + 2), body := g.pre, term := g.term k (k + 3), cost := g.cost } (by simp)
  have h4 := hp { label := lab (k + 3), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp)
  have key : ∀ N, ∀ s t : SbpfState, s.cu.toNat < N → Eqv s t → s.status = 0 → Step p q (At n) true e s (lab k) (lab next) t := by
    intro N
    induction N with
    | zero => intro s t h; omega
    | succ N ih =>
      intro s t hN hst hs
      have f1 : q.final (lab k) t = q.final (lab (k + 1)) t := SbpfCfgProg.final_free hq.progress h2 rfl rfl rfl (hst.status ▸ hs)
      rcases hb.run hq pb hst hs with ⟨m', s₂, t₂, rfl, k2, k3, k4, k5, k6, -⟩ | k1
      · rcases hg.block hq h3 rfl rfl rfl k3 k2 with ⟨s', t', g1, g2, g3, ⟨g4, g5⟩ | ⟨g4, g5⟩⟩ | g1
        · exact (ih s' t' (by omega) g2 g1).before (k4.trans g4) ((f1.trans k5).trans g5) (by omega) fun _ => .inr rfl
        · refine .inl ⟨n, s', t', rfl, g1, g2, k4.trans g4, ?_, by omega, fun _ => by omega⟩
          exact ((f1.trans k5).trans g5).trans (SbpfCfgProg.final_free hq.progress h4 rfl rfl rfl (g2.status ▸ g1))
        · right; rw [k4, f1, k5]; exact g1
      · right; rw [f1]; exact k1
  exact (key _ s t (Nat.lt_succ_self _) hst hs).before rfl
    (SbpfCfgProg.final_free hq.progress h1 rfl rfl rfl (hst.status ▸ hs)) (Nat.le_refl _) fun _ => .inr rfl

end LeanSpv.Sbpf
