import LeanSpv.Vulkan.Trace

/-!
# Subgroups with free memory are lanes that meet (`LeanSpv.Vulkan.LaneRun`)

In `MemMode.free` a load returns the oracle's value whatever the other lanes did, and shared memory
matters only through its extent. Lanes then influence each other only where they meet: at subgroup
collectives and control barriers. `laneN` runs one lane, taking the results of collectives from its oracle
as well, so everything a lane can do is one symbolic evaluation.

`Meets` collects what has to be known of the lanes, each on its own: they finish, they come to the same
meeting points, and the collectives are defined on the operands they bring. `subgroup_runs` concludes that
no execution of the subgroup is undefined, that every one is a run of each lane, and that the results of
collectives are those of `groupEval`. `Meets.of_rows` reduces the hypotheses to a finite check when the
lanes' paths do not depend on what they load.
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory

/-- Close `a = b` by `rfl`, leaving the comparison to the kernel, which evaluates concrete programs far
faster than the elaborator. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (α, a, _) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "kernel_rfl: the goal is not an equation"
  g.assign (Lean.mkApp2 (.const ``Eq.refl [← Lean.Meta.getLevel α]) α a)
  return []

/-! ## Extent of memory -/

/-- The contents of a read-only buffer. -/
def frozen (b : Buffer) : Option (List (Option (BitVec 8))) := match b.readOnly with
  | true => some b.bytes
  | false => none

def bufShape (b : Buffer) : StorageClass × Nat × Nat × Option (List (Option (BitVec 8))) :=
  (b.sc, b.binding, b.bytes.length, frozen b)

/-- The same buffers with the same extents, and read-only buffers with the same contents. -/
def SameShape (m m' : Mem) : Prop := m.map bufShape = m'.map bufShape

theorem SameShape.symm {m m' : Mem} (h : SameShape m m') : SameShape m' m := Eq.symm h
theorem SameShape.trans {m m' m'' : Mem} (h : SameShape m m') (h' : SameShape m' m'') : SameShape m m'' :=
  Eq.trans h h'

theorem find_shape {p : Ptr} : ∀ {m m' : Mem}, SameShape m m' →
    (m.find? (Mem.isAt p)).map bufShape = (m'.find? (Mem.isAt p)).map bufShape
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [SameShape] at h
  | _ :: _, [], h => by simp [SameShape] at h
  | b :: m, b' :: m', h => by
    simp only [SameShape, List.map_cons, List.cons.injEq] at h
    have hb : Mem.isAt p b = Mem.isAt p b' := by
      have := h.1
      simp only [bufShape, Prod.mk.injEq] at this
      simp [Mem.isAt, this.1, this.2.1]
    simp only [List.find?_cons, hb]
    split
    · simp [h.1]
    · exact find_shape h.2

theorem at_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) :
    (m.at? p).map bufShape = (m'.at? p).map bufShape := by
  unfold Mem.at?
  split
  · rfl
  · exact find_shape h

theorem readOnly_shape {b b' : Buffer} (h : bufShape b = bufShape b') : b.readOnly = b'.readOnly ∧ (b.readOnly = true → b = b') := by
  obtain ⟨sc, i, bs, r⟩ := b
  obtain ⟨sc', i', bs', r'⟩ := b'
  simp only [bufShape, frozen, Prod.mk.injEq] at h
  cases r <;> cases r' <;> simp_all

/-- Whether a pointer may be dereferenced depends on the extent only. -/
theorem resolve_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) :
    (∃ r, m.resolve p = .ub r ∧ m'.resolve p = .ub r) ∨
      ∃ b b', m.resolve p = .ok b ∧ m'.resolve p = .ok b' ∧ b.readOnly = b'.readOnly ∧ (b.readOnly = true → b = b') := by
  have hf := at_shape h p
  unfold Mem.resolve
  cases h1 : m.at? p <;> cases h2 : m'.at? p <;> rw [h1, h2] at hf <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hf
  · exact .inl ⟨_, rfl, rfl⟩
  · have hr := readOnly_shape hf
    simp only [bufShape, Prod.mk.injEq] at hf
    obtain ⟨-, -, h4, -⟩ := hf
    simp only [h4]
    split
    · exact .inl ⟨_, rfl, rfl⟩
    · split
      · exact .inr ⟨_, _, rfl, rfl, hr⟩
      · exact .inl ⟨_, rfl, rfl⟩

theorem set_shape (m : Mem) (p : Ptr) (v : BitVec 64) : SameShape (m.set p v) m := by
  unfold SameShape Mem.set
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp]
  split
  · obtain ⟨sc, i, bs, r⟩ := b
    cases r <;> simp [bufShape, frozen, Buffer.store, splice_length]
  · rfl

theorem write_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) (v : BitVec 64) :
    (∃ r, m.write p v = .ub r ∧ m'.write p v = .ub r) ∨
      ∃ n n', m.write p v = .ok n ∧ m'.write p v = .ok n' ∧ SameShape n m ∧ SameShape n' m' := by
  unfold Mem.write
  rcases resolve_shape h p with ⟨r, h1, h2⟩ | ⟨b, b', h1, h2, h3, -⟩
  · exact .inl ⟨r, by simp [h1], by simp [h2]⟩
  · rw [h1, h2]
    simp only [Res.ok_bind, ← h3]
    cases b.readOnly with
    | true => exact .inl ⟨_, rfl, rfl⟩
    | false => exact .inr ⟨_, _, rfl, rfl, set_shape .., set_shape ..⟩

/-- Two outcomes that differ in the contents of shared memory only. -/
def SameUpTo (m : Mem) : Res (Thread × Mem × List Proto) → Res (Thread × Mem × List Proto) → Prop
  | .ub r, .ub r' => r = r'
  | .ok a, .ok b => a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ SameShape a.2.1 m ∧ SameShape b.2.1 m
  | _, _ => False

theorem SameUpTo.bind {α : Type} {m : Mem} (x : Res α) {f g : α → Res (Thread × Mem × List Proto)}
    (h : ∀ a, SameUpTo m (f a) (g a)) : SameUpTo m (x >>= f) (x >>= g) := by
  cases x with
  | ok a => exact h a
  | ub r => exact rfl

theorem storeCell_shape {m m' : Mem} (h : SameShape m m') (th : Thread) (p : Ptr) (v : BitVec 64) :
    (∃ r, storeCell th m p v = .ub r ∧ storeCell th m' p v = .ub r) ∨
      ∃ a n n', storeCell th m p v = .ok (a, n) ∧ storeCell th m' p v = .ok (a, n') ∧
        SameShape n m ∧ SameShape n' m' := by
  unfold storeCell
  split
  · cases th.priv.write p v with
    | ok a => exact .inr ⟨a, m, m', rfl, rfl, rfl, rfl⟩
    | ub r => exact .inl ⟨r, rfl, rfl⟩
  · rcases write_shape h p v with ⟨r, h1, h2⟩ | ⟨n, n', h1, h2, h3, h4⟩
    · exact .inl ⟨r, by rw [h1]; rfl, by rw [h2]; rfl⟩
    · exact .inr ⟨_, n, n', by rw [h1]; rfl, by rw [h2]; rfl, h3, h4⟩

theorem storeCell_free {m m' : Mem} (h : SameShape m m') (th : Thread) (p : Ptr) (v : BitVec 64)
    {f g : Mem × Mem → Res (Thread × Mem × List Proto)}
    (hk : ∀ a n n', SameShape n m → SameShape n' m → SameUpTo m (f (a, n)) (g (a, n'))) :
    SameUpTo m (storeCell th m p v >>= f) (storeCell th m' p v >>= g) := by
  rcases storeCell_shape h th p v with ⟨r, h1, h2⟩ | ⟨a, n, n', h1, h2, h3, h4⟩
  · rw [h1, h2]; exact rfl
  · rw [h1, h2]; exact hk _ _ _ h3 (h4.trans h.symm)

theorem storeAll_shape (p : Ptr) (acc : Access) : ∀ (l : MemLayout) (xs : List Scalar) (th : Thread) {m m' : Mem},
    SameShape m m' → (∃ r, storeAll p acc l xs th m = .ub r ∧ storeAll p acc l xs th m' = .ub r) ∨
      ∃ a n n' es, storeAll p acc l xs th m = .ok (a, n, es) ∧ storeAll p acc l xs th m' = .ok (a, n', es) ∧
        SameShape n m ∧ SameShape n' m'
  | [], [], th, m, m', _ => .inr ⟨_, m, m', _, rfl, rfl, rfl, rfl⟩
  | [], _ :: _, _, _, _, _ => .inl ⟨_, rfl, rfl⟩
  | _ :: _, [], _, _, _, _ => .inl ⟨_, rfl, rfl⟩
  | x :: l, s :: xs, th, m, m', h => by
    simp only [storeAll]
    cases s.toCell x.2 with
    | ub r => exact .inl ⟨r, rfl, rfl⟩
    | ok v =>
      simp only [Res.ok_bind]
      rcases storeCell_shape h th (p.member x) v with ⟨r, h1, h2⟩ | ⟨a, n, n', h1, h2, h3, h4⟩
      · exact .inl ⟨r, by rw [h1]; rfl, by rw [h2]; rfl⟩
      · rw [h1, h2]
        simp only [Res.ok_bind]
        have hn : SameShape n n' := (h3.trans h).trans h4.symm
        rcases storeAll_shape p acc l xs { th with priv := a } hn with ⟨r, g1, g2⟩ | ⟨b, k, k', es, g1, g2, g3, g4⟩
        · exact .inl ⟨r, by rw [g1]; rfl, by rw [g2]; rfl⟩
        · exact .inr ⟨b, k, k', _, by rw [g1]; rfl, by rw [g2]; rfl, g3.trans h3, g4.trans h4⟩

theorem storeAll_free {m m' : Mem} (h : SameShape m m') (p : Ptr) (acc : Access) (l : MemLayout) (xs : List Scalar)
    (th : Thread) {f g : Mem × Mem × List Proto → Res (Thread × Mem × List Proto)}
    (hk : ∀ a n n' es, SameShape n m → SameShape n' m → SameUpTo m (f (a, n, es)) (g (a, n', es))) :
    SameUpTo m (storeAll p acc l xs th m >>= f) (storeAll p acc l xs th m' >>= g) := by
  rcases storeAll_shape p acc l xs th h with ⟨r, h1, h2⟩ | ⟨a, n, n', es, h1, h2, h3, h4⟩
  · rw [h1, h2]; exact rfl
  · rw [h1, h2]; exact hk _ _ _ _ h3 (h4.trans h.symm)

theorem loadCell_free {m m' : Mem} (h : SameShape m m') (rv : Oracle) (th : Thread) (p : Ptr) :
    loadCell .free rv th m p = loadCell .free rv th m' p := by
  unfold loadCell
  split
  · rfl
  · rcases resolve_shape h p with ⟨r, h1, h2⟩ | ⟨b, b', h1, h2, h3, h4⟩
    · simp [h1, h2]
    · simp only [h1, h2, Res.ok_bind, ← h3]
      cases hr : b.readOnly with
      | false => rfl
      | true => simp only [Mem.read, h1, h2, Res.ok_bind, h4 hr]

theorem loadAll_free {m m' : Mem} (h : SameShape m m') (rv : Oracle) (th : Thread) (p : Ptr) (acc : Access) :
    ∀ l : MemLayout, loadAll .free rv th m p acc l = loadAll .free rv th m' p acc l
  | [] => rfl
  | x :: l => by simp only [loadAll, loadCell_free h, loadAll_free h rv th p acc l]

theorem execInstr_free {m m' : Mem} (h : SameShape m m') (rv : Oracle) (th : Thread) (i : Instr) :
    SameUpTo m (execInstr .free rv th m i) (execInstr .free rv th m' i) := by
  have keep : ∀ (t : Thread) (e : List Proto), SameUpTo m (.ok (t, m, e)) (.ok (t, m', e)) :=
    fun t e => ⟨rfl, rfl, rfl, h.symm⟩
  cases i <;> simp only [execInstr]
  case store =>
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
    exact storeCell_free h th _ _ fun _ _ _ h1 h2 => ⟨rfl, rfl, h1, h2⟩
  case load =>
    refine .bind _ fun _ => .bind _ fun _ => ?_
    rw [loadCell_free h]
    exact .bind _ fun _ => keep _ _
  case atomicRmw =>
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
    rw [loadCell_free h]
    refine .bind _ fun _ => ?_
    exact storeCell_free h th _ _ fun _ _ _ h1 h2 => ⟨rfl, rfl, h1, h2⟩
  case atomicCompareExchange =>
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      .bind _ fun _ => ?_
    rw [loadCell_free h]
    refine .bind _ fun _ => ?_
    split
    · exact storeCell_free h th _ _ fun _ _ _ h1 h2 => ⟨rfl, rfl, h1, h2⟩
    · exact keep _ _
  case arrayLength p offset stride =>
    refine .bind _ fun _ => .bind _ fun q => ?_
    have hf := at_shape h q
    cases h1 : m.at? q <;> cases h2 : m'.at? q <;> rw [h1, h2] at hf <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, bufShape,
        Prod.mk.injEq] at hf
    · exact rfl
    · simp only [Res.ofOption, Res.ok_bind, hf.2.2]; exact keep _ _
  case loadComposite =>
    refine .bind _ fun _ => .bind _ fun _ => ?_
    rw [loadAll_free h]
    exact .bind _ fun _ => keep _ _
  case storeComposite =>
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
    exact storeAll_free h _ _ _ _ th fun _ _ _ _ h1 h2 => ⟨rfl, rfl, h1, h2⟩
  case copyMemory =>
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
    rw [loadAll_free h]
    refine .bind _ fun _ => ?_
    exact storeAll_free h _ _ _ _ th fun _ _ _ _ h1 h2 => ⟨rfl, rfl, h1, h2⟩
  case convertPtrToU =>
    refine .bind _ fun _ => .bind _ fun _ => ?_
    split
    · exact keep _ _
    · exact rfl
  case compositeExtract =>
    refine .bind _ fun v => ?_
    cases v with
    | scalar => exact rfl
    | comp => exact .bind _ fun _ => keep _ _
  case «variable» => split <;> first | exact keep _ _ | exact rfl
  all_goals first
    | exact rfl
    | exact keep _ _
    | exact .bind _ fun _ => keep _ _
    | exact .bind _ fun _ => .bind _ fun _ => keep _ _
    | exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => keep _ _
    | exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => keep _ _
    | exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => keep _ _
    | exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
        .bind _ fun _ => keep _ _

theorem laneExec_free {prog : Prog} {m m' : Mem} (h : SameShape m m') (rv : Oracle) (th : Thread) :
    SameUpTo m (laneExec prog .free rv th m) (laneExec prog .free rv th m') := by
  unfold laneExec
  split
  · exact .bind _ fun _ => ⟨rfl, rfl, rfl, h.symm⟩
  · exact execInstr_free h rv th _
  · exact .bind _ fun _ => ⟨rfl, rfl, rfl, h.symm⟩
  · exact rfl

/-! ## One lane -/

/-- An event as its lane determines it: without thread and number, and with barrier instance 0. -/
structure LaneEvent where
  kind   : EventKind
  scope  : Scope
  sem    : MemSemMask
  isPriv : Bool := false
  deriving DecidableEq, Repr

def eraseKind : EventKind → EventKind
  | .controlBarrier _ s => .controlBarrier 0 s
  | k => k

def erase (e : Emit) : LaneEvent := ⟨eraseKind e.kind, e.memScope, e.memSem, e.isPriv⟩

def laneEvent (p : Proto) : LaneEvent := ⟨p.1, p.2.scope, p.2.sem, p.2.isPriv⟩

theorem erase_emits {n : Nat} {env : Env} (t : Fin n) (po : Nat) {evs : List Proto} (h : NoBarrier evs) :
    (emits env t po evs).map erase = evs.map laneEvent := by
  apply List.ext_getElem
  · simp [emits]
  · intro i h1 h2
    have hi : i < evs.length := by simpa using h2
    have hk : eraseKind evs[i].1 = evs[i].1 := by
      have := h _ (List.getElem_mem hi)
      unfold eraseKind; split
      · rename_i d s he; exact absurd he (this d s)
      · rfl
    simp [emits, erase, laneEvent, hk]

/-- How the result `r` of a collective is read off an oracle value. -/
abbrev Results := Id → Oracle → Value

/-- One step of a running lane with oracle value `rv`, in memory of the extent of `M`. -/
def laneF (prog : Prog) (M : Mem) (dec : Results) (rv : Oracle) (th : Thread) :
    Option (Thread × List LaneEvent) :=
  match th.running, siteAt prog th.dyn.label th.pc with
  | false, _ => none
  | true, some (.instr _ (.controlBarrier x m s)) =>
    some ({ th with pc := th.pc + 1, po := th.po + 1 }, [⟨.controlBarrier 0 x, m, s, false⟩])
  | true, some (.instr _ (.group r _ args)) => match th.getAll args with
    | .ub _ => none
    | .ok _ => some (th.def_ r (dec r rv), [])
  | true, _ => match laneExec prog .free rv th M with
    | .ub _ => none
    | .ok (th', _, evs) => some ({ th' with po := th'.po + evs.length }, evs.map laneEvent)

/-- `k` steps; step `j` has the oracle value `o j`. -/
def laneN (prog : Prog) (M : Mem) (dec : Results) (o : Nat → Oracle) :
    Nat → Thread → Option (Thread × List LaneEvent)
  | 0, th => some (th, [])
  | k + 1, th => match laneN prog M dec o k th with
    | none => none
    | some (th', es) => match laneF prog M dec (o k) th' with
      | none => none
      | some (th'', es') => some (th'', es ++ es')

variable {prog : Prog} {M : Mem} {dec : Results}

theorem laneN_congr {o o' : Nat → Oracle} : ∀ {k : Nat} {th : Thread}, (∀ j, j < k → o j = o' j) →
    laneN prog M dec o k th = laneN prog M dec o' k th
  | 0, _, _ => rfl
  | k + 1, th, h => by
    simp only [laneN, laneN_congr (k := k) fun j hj => h j (by omega), h k (by omega)]

theorem laneN_some_of_le {o : Nat → Oracle} {th : Thread} {k K : Nat} (hk : k ≤ K)
    (h : (laneN prog M dec o K th).isSome) : (laneN prog M dec o k th).isSome := by
  induction K with
  | zero => obtain rfl : k = 0 := by omega
            exact h
  | succ K ih =>
    rcases Nat.lt_or_ge k (K + 1) with hx | hx
    · refine ih (by omega) ?_
      simp only [laneN] at h
      cases hN : laneN prog M dec o K th <;> simp_all
    · obtain rfl : k = K + 1 := by omega
      exact h

theorem laneF_running {rv : Oracle} {th : Thread} (h : (laneF prog M dec rv th).isSome) :
    th.running = true := by
  unfold laneF at h
  cases hr : th.running
  · rw [hr] at h; simp at h
  · rfl

/-- After a step of a run, the lane was running. -/
theorem laneN_running {o : Nat → Oracle} {th : Thread} {j k : Nat} {r r' : Thread × List LaneEvent}
    (hj : laneN prog M dec o j th = some r) (hk : laneN prog M dec o k th = some r') (h : j < k) :
    r.1.running = true := by
  have := laneN_some_of_le (k := j + 1) h (hk ▸ rfl : (laneN prog M dec o k th).isSome)
  simp only [laneN, hj] at this
  exact laneF_running (rv := o j) (M := M) (dec := dec) (prog := prog) (by
    cases hF : laneF prog M dec (o j) r.1 <;> simp_all)

/-- A lane that finishes after `K` steps is running before, and takes no other number of steps. -/
theorem laneN_final {o : Nat → Oracle} {th : Thread} {k K : Nat} {r r' : Thread × List LaneEvent}
    (hr : laneN prog M dec o K th = some r) (hf : r.1.running = false)
    (h : laneN prog M dec o k th = some r') :
    (k < K ∧ r'.1.running = true) ∨ (k = K ∧ r' = r) := by
  rcases Nat.lt_trichotomy k K with hx | rfl | hx
  · exact .inl ⟨hx, laneN_running h hr hx⟩
  · exact .inr ⟨rfl, Option.some.inj (h.symm.trans hr)⟩
  · rw [laneN_running hr h hx] at hf; cases hf

/-! ## Projection -/

variable {n : Nat} {env : Env}

theorem step_ub {s s' : State n} {ev : List Emit} {pol : SimtStepPolicy} {c : Choice n}
    (h : step pol env prog s c = some (s', ev)) : s.core.ub = none := step_defined h

/-- The event of lane `u` in a barrier step. -/
theorem ofThread_barrier (act : Fin n → Bool) (po : Fin n → Nat) (k : EventKind) (m : Scope)
    (sem : MemSemMask) (u : Fin n) :
    ofThread ((lanes act).map fun (v : Fin n) => Emit.mk (env.tid v) (po v) k m sem false) (env.tid u) =
      if act u = true then [Emit.mk (env.tid u) (po u) k m sem false] else [] := by
  unfold ofThread
  rw [List.filter_map]
  have hf : (lanes act).filter ((fun e : Emit => e.thread == env.tid u) ∘ fun (v : Fin n) =>
      Emit.mk (env.tid v) (po v) k m sem false) = (lanes act).filter (fun v => v == u) := by
    apply List.filter_congr
    intro v _
    simp only [Function.comp]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨fun h => Fin.ext (tid_inj h), fun h => h ▸ rfl⟩
  rw [hf, lanes_filter_eq]
  split <;> rfl

/-- A program point where lanes meet: a collective or a control barrier. -/
def Meeting (prog : Prog) (x : Dyn × Nat) : Prop := classAt prog x.1.label x.2 = .subgroup

instance (prog : Prog) (x : Dyn × Nat) : Decidable (Meeting prog x) := by unfold Meeting; infer_instance

/-- Where a lane is. -/
def here (th : Thread) : Dyn × Nat := (th.dyn, th.pc)

/-- A lane step elsewhere is one step of `laneF`, and concerns no other lane. It is undefined only if
`laneF` is. -/
theorem laneStep_free (hm : env.memMode = .free) {c : Core n} (hM : SameShape c.mem M) {t : Fin n}
    (hr : (c.threads t).running = true) (hs : ¬ Meeting prog (here (c.threads t))) {rv : Oracle}
    {r : Thread × List LaneEvent} (hF : laneF prog M dec rv (c.threads t) = some r) :
    (laneStep env prog t rv c).1.ub = c.ub ∧ SameShape (laneStep env prog t rv c).1.mem M ∧
    r = ((laneStep env prog t rv c).1.threads t, (ofThread (laneStep env prog t rv c).2 (env.tid t)).map erase) ∧
    ∀ u, u ≠ t → (laneStep env prog t rv c).1.threads u = c.threads u ∧
      ofThread (laneStep env prog t rv c).2 (env.tid u) = [] := by
  have hx := laneExec_free (prog := prog) hM rv (c.threads t)
  have hF' : (match laneExec prog .free rv (c.threads t) M with
      | .ub _ => none
      | .ok (th', _, evs) => some ({ th' with po := th'.po + evs.length }, evs.map laneEvent)) = some r := by
    unfold laneF at hF
    rw [hr] at hF
    split at hF
    · cases hF
    · rename_i hsite; exact absurd (by simp only [Meeting, here, classAt, hsite, Instr.cls]) hs
    · rename_i hsite; exact absurd (by simp only [Meeting, here, classAt, hsite, Instr.cls]) hs
    · exact hF
  split at hF'
  · cases hF'
  rename_i b1 b2 b3 hM'
  cases hF'
  rw [hM'] at hx
  unfold laneStep
  rw [hm]
  cases hok : laneExec prog .free rv (c.threads t) c.mem with
  | ub => rw [hok] at hx; cases hx
  | ok a =>
    obtain ⟨a1, a2, a3⟩ := a
    rw [hok] at hx
    obtain ⟨h1, h2, h3, -⟩ := hx
    simp only at h1 h2 h3
    subst h1 h2
    refine ⟨rfl, h3.trans hM, ?_, fun u hu => ⟨by simp [setLane, hu], ?_⟩⟩
    · simp only
      rw [ofThread_emits, ite_eq_left rfl, erase_emits t _ (laneExec_kind hok)]
      simp [setLane]
    · simp only
      rw [ofThread_emits, ite_eq_right hu]

theorem laneF_follows {rv : Oracle} {th : Thread} {r : Thread × List LaneEvent}
    (h : laneF prog M dec rv th = some r) : th.follows r.1 := by
  unfold laneF at h
  split at h
  · cases h
  · cases h; exact follows_next rfl rfl rfl rfl rfl
  · split at h
    · cases h
    · cases h; exact follows_next rfl rfl rfl rfl rfl
  · split at h
    · cases h
    · rename_i hx; cases h; exact follows_po (laneExec_follows hx) _

/-- A lane that cannot reach a dynamic block does not reach it later in its run. -/
theorem laneN_gone {d : Dyn} {o : Nat → Oracle} {th : Thread} {k : Nat} : ∀ {j : Nat}, k ≤ j →
    ∀ {r r' : Thread × List LaneEvent}, laneN prog M dec o k th = some r → laneN prog M dec o j th = some r' →
    r.1.gone d → r'.1.gone d
  | 0, hk, r, r', h, h', hg => by
    obtain rfl : k = 0 := by omega
    rw [h] at h'; cases h'; exact hg
  | j + 1, hk, r, r', h, h', hg => by
    rcases Nat.lt_or_ge j k with hx | hx
    · obtain rfl : k = j + 1 := by omega
      rw [h] at h'; cases h'; exact hg
    · simp only [laneN] at h'
      split at h'
      · cases h'
      · rename_i th₁ es h1
        split at h'
        · cases h'
        · rename_i th₂ es' h2
          cases h'
          exact gone_of_follows (th' := th₂) (laneF_follows (r := (th₂, es')) h2) (laneN_gone (j := j) hx h h1 hg)

/-! ## Lanes that meet -/

/-- First operands of a collective, or none. -/
def operands (args : List Id) (th : Thread) : List Value := (th.getAll args).getD []

/-- With oracle `o`, the run of a lane from `th` is at `x` after `j` steps, in state `th'`. -/
def Passes (prog : Prog) (M : Mem) (dec : Results) (o : Nat → Oracle) (th : Thread) (x : Dyn × Nat) (j : Nat)
    (th' : Thread) : Prop :=
  (∃ es, laneN prog M dec o j th = some (th', es)) ∧ th'.running = true ∧ here th' = x

theorem Passes.congr {o o' : Nat → Oracle} {th th' : Thread} {x : Dyn × Nat} {j : Nat}
    (h : Passes prog M dec o th x j th') (ho : ∀ i, i < j → o i = o' i) : Passes prog M dec o' th x j th' :=
  ⟨by rw [← laneN_congr ho]; exact h.1, h.2⟩

/-- **What the lanes of a subgroup have to do on their own.** `part x` are the lanes that come to the
meeting point `x`, whatever their loads return. -/
structure Meets (env : Env) (prog : Prog) (M : Mem) (dec : Fin n → Results) (th₀ : Fin n → Thread)
    (part : Dyn × Nat → Fin n → Bool) : Prop where
  /-- Each lane finishes without undefined behaviour. -/
  finish  : ∀ t o, ∃ K r, laneN prog M (dec t) o K (th₀ t) = some r ∧ r.1.running = false
  joins   : ∀ t o x j th, Meeting prog x → Passes prog M (dec t) o (th₀ t) x j th → part x t = true
  reaches : ∀ t o x, Meeting prog x → part x t = true → ∃ j th, Passes prog M (dec t) o (th₀ t) x j th
  /-- A lane passes a meeting point once. -/
  once    : ∀ t o x j j' th th', Meeting prog x → Passes prog M (dec t) o (th₀ t) x j th →
    Passes prog M (dec t) o (th₀ t) x j' th' → j = j'
  /-- Barriers that need all invocations get them. -/
  full    : ∀ x b e m s, siteAt prog x.1.label x.2 = some (.instr b (.controlBarrier e m s)) →
    env.needsAll e = true → ∀ t u, part x t = true → part x u = true
  /-- The collectives are defined, and their results are among those that `dec` gives. -/
  eval    : ∀ x b r op args, siteAt prog x.1.label x.2 = some (.instr b (.group r op args)) →
    ∀ (o : Fin n → Nat → Oracle) (j : Fin n → Nat) (ths : Fin n → Thread),
    (∀ t, part x t = true → Passes prog M (dec t) (o t) (th₀ t) x (j t) (ths t)) →
    ∀ t, part x t = true → ∃ rv, groupEval op (part x) (fun u => operands args (ths u)) t = .ok (dec t r rv)

section
variable {dec : Fin n → Results} {th₀ : Fin n → Thread} {part : Dyn × Nat → Fin n → Bool}

/-- Lane `t`'s run with oracle `o t` has passed `x` within its first `k t` steps. -/
def Past (prog : Prog) (M : Mem) (dec : Fin n → Results) (th₀ : Fin n → Thread) (o : Fin n → Nat → Oracle)
    (k : Fin n → Nat) (x : Dyn × Nat) (t : Fin n) : Prop :=
  ∃ j th, j < k t ∧ Passes prog M (dec t) (o t) (th₀ t) x j th

/-- The oracle's results of the collective at `x` are those of `groupEval`. -/
def Agreed (prog : Prog) (M : Mem) (dec : Fin n → Results) (th₀ : Fin n → Thread)
    (part : Dyn × Nat → Fin n → Bool) (o : Fin n → Nat → Oracle) (x : Dyn × Nat) : Prop :=
  ∀ b r op args, siteAt prog x.1.label x.2 = some (.instr b (.group r op args)) →
    ∃ (j : Fin n → Nat) (ths : Fin n → Thread),
      (∀ t, part x t = true → Passes prog M (dec t) (o t) (th₀ t) x (j t) (ths t)) ∧
      ∀ t, part x t = true → groupEval op (part x) (fun u => operands args (ths u)) t = .ok (dec t r (o t (j t)))

/-- What is known of a subgroup reached from lanes `th₀`: lane `t` has made `k t` steps of its run. -/
structure Runs (env : Env) (prog : Prog) (M : Mem) (dec : Fin n → Results) (th₀ : Fin n → Thread)
    (part : Dyn × Nat → Fin n → Bool) (tr : List Emit) (c : Core n) (o : Fin n → Nat → Oracle) (k : Fin n → Nat) :
    Prop where
  defined  : c.ub = none
  shape    : SameShape c.mem M
  lane     : ∀ t, laneN prog M (dec t) (o t) (k t) (th₀ t) =
    some (c.threads t, (ofThread tr (env.tid t)).map erase)
  together : ∀ x, Meeting prog x → ∀ t u, part x t = true → part x u = true →
    Past prog M dec th₀ o k x t → Past prog M dec th₀ o k x u
  agreed   : ∀ x t, part x t = true → Past prog M dec th₀ o k x t → Agreed prog M dec th₀ part o x

/-- Give the lanes in `A` their next oracle values. -/
def extend (o : Fin n → Nat → Oracle) (k : Fin n → Nat) (A : Fin n → Bool) (rv : Fin n → Oracle) :
    Fin n → Nat → Oracle := fun t j => if A t = true ∧ j = k t then rv t else o t j

theorem extend_old {o : Fin n → Nat → Oracle} {k : Fin n → Nat} {A : Fin n → Bool} {rv : Fin n → Oracle}
    {t : Fin n} {j : Nat} (h : j < k t) : extend o k A rv t j = o t j := by
  simp [extend, Nat.ne_of_lt h]

theorem past_extend {o : Fin n → Nat → Oracle} {k : Fin n → Nat} {A : Fin n → Bool} {rv : Fin n → Oracle}
    {x : Dyn × Nat} {t : Fin n} {c : Thread} {es : List LaneEvent}
    (hl : laneN prog M (dec t) (o t) (k t) (th₀ t) = some (c, es)) (hr : A t = true → c.running = true) :
    Past prog M dec th₀ (extend o k A rv) (fun t => if A t then k t + 1 else k t) x t ↔
      Past prog M dec th₀ o k x t ∨ (A t = true ∧ here c = x) := by
  constructor
  · rintro ⟨j, th, hj, hp⟩
    rcases Nat.lt_or_ge j (k t) with hx | hx
    · exact .inl ⟨j, th, hx, hp.congr fun i hi => extend_old (by omega)⟩
    · right
      cases ha : A t
      · simp only [ha, Bool.false_eq_true, ite_false] at hj; omega
      · simp only [ha, ite_true] at hj
        obtain rfl : j = k t := by omega
        have h1 := hp.congr (o' := o t) fun i hi => extend_old hi
        obtain ⟨⟨es', h2⟩, -, h3⟩ := h1
        rw [hl] at h2; cases h2
        exact ⟨rfl, h3⟩
  · rintro (⟨j, th, hj, hp⟩ | ⟨ha, hx⟩)
    · exact ⟨j, th, by simp only; split <;> omega, hp.congr fun i hi => (extend_old (by omega)).symm⟩
    · refine ⟨k t, c, by simp [ha], ⟨es, ?_⟩, hr ha, hx⟩
      rw [← hl]; exact laneN_congr fun i hi => extend_old hi

theorem Agreed.extend {o : Fin n → Nat → Oracle} {k : Fin n → Nat} {A : Fin n → Bool} {rv : Fin n → Oracle}
    (hm : Meets env prog M dec th₀ part) {x : Dyn × Nat} (hx : Meeting prog x)
    (hp : ∀ t, part x t = true → Past prog M dec th₀ o k x t) (h : Agreed prog M dec th₀ part o x) :
    Agreed prog M dec th₀ part (extend o k A rv) x := by
  intro b r op args hs
  obtain ⟨j, ths, h1, h2⟩ := h b r op args hs
  have hlt : ∀ t, part x t = true → j t < k t := fun t ht => by
    obtain ⟨j', th', hj', hp'⟩ := hp t ht
    rw [hm.once t (o t) x (j t) j' _ _ hx (h1 t ht) hp']; exact hj'
  exact ⟨j, ths, fun t ht => (h1 t ht).congr fun i hi => (extend_old (by have := hlt t ht; omega)).symm,
    fun t ht => by rw [extend_old (hlt t ht)]; exact h2 t ht⟩

/-- A running lane can take its next step, with any oracle value. -/
theorem Runs.next (hm : Meets env prog M dec th₀ part) {tr : List Emit} {c : Core n} {o : Fin n → Nat → Oracle}
    {k : Fin n → Nat} (h : Runs env prog M dec th₀ part tr c o k) (t : Fin n) (rv : Oracle)
    (hr : (c.threads t).running = true) : ∃ r, laneF prog M (dec t) rv (c.threads t) = some r := by
  have hN := h.lane t
  let o' : Nat → Oracle := fun j => if j = k t then rv else o t j
  obtain ⟨K, r, hr', hfin⟩ := hm.finish t o'
  have h0 : laneN prog M (dec t) o' (k t) (th₀ t) = _ :=
    (laneN_congr fun j hj => by simp [o', Nat.ne_of_lt hj]).trans hN
  rcases laneN_final hr' hfin h0 with h1 | ⟨-, h1⟩
  · have h2 := laneN_some_of_le (k := k t + 1) h1.1 (hr' ▸ rfl : (laneN prog M (dec t) o' K (th₀ t)).isSome)
    simp only [laneN, h0] at h2
    simp only [o', ite_true] at h2
    cases hF : laneF prog M (dec t) rv (c.threads t) with
    | none => rw [hF] at h2; cases h2
    | some r => exact ⟨r, rfl⟩
  · rw [← h1] at hfin; rw [hr] at hfin; cases hfin

/-- One step keeps `Runs`: the lanes in `A` each take a step of their run, with the oracle values `rv`. -/
theorem Runs.step (hm : Meets env prog M dec th₀ part) (hf : env.memMode = .free) {s s' : State n}
    {tr ev : List Emit} {c : Choice n} {o : Fin n → Nat → Oracle} {k : Fin n → Nat}
    (h : Runs env prog M dec th₀ part tr s.core o k) (hs : Simt.step SSO env prog s c = some (s', ev)) :
    ∃ (A : Fin n → Bool) (rv : Fin n → Oracle),
      (∀ u, A u = true → laneF prog M (dec u) (rv u) (s.core.threads u) =
        some (s'.core.threads u, (ofThread ev (env.tid u)).map erase)) ∧
      (∀ u, A u = false → s'.core.threads u = s.core.threads u ∧ ofThread ev (env.tid u) = []) ∧
      (∀ t, c = .group t → A = part (here (s.core.threads t)) ∧
        A = s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc) ∧
      Runs env prog M dec th₀ part (tr ++ ev) s'.core (extend o k A rv) (fun t => if A t then k t + 1 else k t) := by
  -- a running lane can take its next step with any oracle value
  have next : ∀ t rv, (s.core.threads t).running = true →
      ∃ r, laneF prog M (dec t) rv (s.core.threads t) = some r := h.next hm
  -- the runs after the lanes in `A` have taken a step
  have lane' : ∀ (A : Fin n → Bool) (rv : Fin n → Oracle),
      (∀ t, A t = true → laneF prog M (dec t) (rv t) (s.core.threads t) =
        some (s'.core.threads t, (ofThread ev (env.tid t)).map erase)) →
      (∀ t, A t = false → s'.core.threads t = s.core.threads t ∧ ofThread ev (env.tid t) = []) →
      ∀ t, laneN prog M (dec t) (extend o k A rv t) (if A t then k t + 1 else k t) (th₀ t) =
        some (s'.core.threads t, (ofThread (tr ++ ev) (env.tid t)).map erase) := by
    intro A rv h1 h2 t
    have h0 : laneN prog M (dec t) (extend o k A rv t) (k t) (th₀ t) = _ :=
      (laneN_congr fun j hj => extend_old hj).trans (h.lane t)
    rw [ofThread_append, List.map_append]
    cases ha : A t
    · simp only [Bool.false_eq_true, ite_false, h0, h2 t ha, List.map_nil, List.append_nil]
    · have : extend o k A rv t (k t) = rv t := by simp [extend, ha]
      simp only [ite_true, laneN, h0, this, h1 t ha]
  rcases sso_step hs with ⟨t, rv, rfl, hr, hc, rfl⟩ | ⟨t, b, i, rfl, hcls, hsite, hc, rfl⟩
  · -- a lane on its own
    have hnm : ¬ Meeting prog (here (s.core.threads t)) := by
      intro hcl
      simp only [Meeting, here] at hcl
      simp only [Simt.step] at hs
      simp [hcl, SimtStepPolicy.mode, Mode.laneOk] at hs
    obtain ⟨r, hF⟩ := next t rv hr
    obtain ⟨h0, h1, h2, h3⟩ := laneStep_free (env := env) hf h.shape hr hnm hF
    rw [← hc] at h0 h1 h2 h3
    have hA : ∀ u : Fin n, (u == t) = true → (s.core.threads u).running = true := fun u hu => by
      rw [beq_iff_eq.mp hu]; exact hr
    have hpast : ∀ x, Meeting prog x → ∀ u,
        (Past prog M dec th₀ (extend o k (· == t) fun _ => rv) (fun u => if (u == t) = true then k u + 1 else k u) x u ↔
          Past prog M dec th₀ o k x u) := by
      intro x hx u
      rw [past_extend (h.lane u) (hA u)]
      refine ⟨fun hp => hp.resolve_right fun ⟨hu, he⟩ => hnm ?_, .inl⟩
      rw [← beq_iff_eq.mp hu, he]; exact hx
    have m1 : ∀ u, (u == t) = true → laneF prog M (dec u) rv (s.core.threads u) =
        some (s'.core.threads u, (ofThread (laneStep env prog t rv s.core).2 (env.tid u)).map erase) := by
      intro u hu; obtain rfl := beq_iff_eq.mp hu; rw [hF, h2]
    have m2 := fun u (hu : (u == t) = false) => h3 u (by simpa using hu)
    refine ⟨(· == t), fun _ => rv, m1, m2, fun _ h => (by cases h), h0.trans h.defined, h1,
      lane' (· == t) (fun _ => rv) m1 m2, ?_, ?_⟩
    · intro x hx u v hu hv hp
      exact (hpast x hx v).2 (h.together x hx u v hu hv ((hpast x hx u).1 hp))
    · intro x u hu hp b r op args hsx
      have hx : Meeting prog x := by simp only [Meeting, classAt, hsx, Instr.cls]
      have hp' := (hpast x hx u).1 hp
      exact (h.agreed x u hu hp').extend hm hx (fun v hv => h.together x hx u v hu hv hp') b r op args hsx
  · -- a meeting
    obtain ⟨hr, hal⟩ : (s.core.threads t).running = true ∧
        s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true := by
      simp only [Simt.step] at hs
      split at hs
      · rename_i hen; simp only [Bool.and_eq_true] at hen; exact ⟨hen.1.2, hen.2⟩
      · cases hs
    generalize hx' : here (s.core.threads t) = x
    have hd : (s.core.threads t).dyn = x.1 := by rw [← hx']; rfl
    have hpc : (s.core.threads t).pc = x.2 := by rw [← hx']; rfl
    rw [hd, hpc] at hal hsite hc lane' ⊢
    have hx : Meeting prog x := by simp only [Meeting, classAt, hsite, hcls]
    have hN := fun u => h.lane u
    have at_ : ∀ {u}, s.core.atSite x.1 x.2 u = true ↔
        (s.core.threads u).running = true ∧ here (s.core.threads u) = x := by
      intro u
      simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq, here, Prod.ext_iff, and_assoc]
    have pass : ∀ {u}, s.core.atSite x.1 x.2 u = true →
        Passes prog M (dec u) (o u) (th₀ u) x (k u) (s.core.threads u) :=
      fun hu => ⟨⟨_, hN _⟩, at_.1 hu⟩
    have part_t : part x t = true := hm.joins t (o t) x _ _ hx (pass (at_.2 ⟨hr, hx'⟩))
    have not_past : ∀ u, part x u = true → ¬ Past prog M dec th₀ o k x u := by
      intro u hu hp
      obtain ⟨j, th, hj, hp'⟩ := h.together x hx u t hu part_t hp
      have := hm.once t (o t) x _ _ _ _ hx hp' (pass (at_.2 ⟨hr, hx'⟩))
      omega
    -- the lanes that take part are those that ever come here
    have hact : s.core.atSite x.1 x.2 = part x := by
      funext u
      rw [Bool.eq_iff_iff]
      refine ⟨fun hu => hm.joins u (o u) x _ _ hx (pass hu), fun hu => ?_⟩
      obtain ⟨j, th, hp⟩ := hm.reaches u (o u) x hx hu
      have hj : k u ≤ j := Nat.le_of_not_lt fun hj => not_past u hu ⟨j, th, hj, hp⟩
      obtain ⟨⟨es, hj'⟩, hrun, hat⟩ := hp
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rw [hN u] at hj'; cases hj'; exact at_.2 ⟨hrun, hat⟩
      have hru := laneN_running (hN u) hj' hlt
      simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const] at hal
      have hau := hal u
      simp only at hru
      simp only [hru, Bool.not_true, Bool.false_or] at hau
      split at hau
      · rename_i hd'
        exact at_.2 ⟨hru, Prod.ext hd' (by simpa [here] using hau)⟩
      · rename_i hd'
        rcases laneN_gone hj (hN u) hj' (.inr ⟨hd', by simpa using hau⟩) with h3 | h3
        · simp only at h3; rw [hrun] at h3; cases h3
        · exact absurd (congrArg Prod.fst hat) h3.1
    rw [hact] at hc lane' ⊢
    have run_part : ∀ u, part x u = true → (s.core.threads u).running = true ∧ here (s.core.threads u) = x :=
      fun u hu => at_.1 (by rw [hact]; exact hu)
    have pass' : ∀ u, part x u = true → Passes prog M (dec u) (o u) (th₀ u) x (k u) (s.core.threads u) :=
      fun u hu => pass (by rw [hact]; exact hu)
    -- what is left to show once the step of each lane is known
    have finish : ∀ rv : Fin n → Oracle, s'.core.ub = none → SameShape s'.core.mem M →
        (∀ u, part x u = true → laneF prog M (dec u) (rv u) (s.core.threads u) =
          some (s'.core.threads u, (ofThread (groupStep env i (part x) s.core).2 (env.tid u)).map erase)) →
        (∀ u, part x u = false → s'.core.threads u = s.core.threads u ∧
          ofThread (groupStep env i (part x) s.core).2 (env.tid u) = []) →
        (∀ b r op args, siteAt prog x.1.label x.2 = some (.instr b (.group r op args)) → ∀ u, part x u = true →
          groupEval op (part x) (fun v => operands args (s.core.threads v)) u = .ok (dec u r (rv u))) →
        ∃ (A : Fin n → Bool) (rv : Fin n → Oracle),
          (∀ u, A u = true → laneF prog M (dec u) (rv u) (s.core.threads u) =
            some (s'.core.threads u, (ofThread (groupStep env i (part x) s.core).2 (env.tid u)).map erase)) ∧
          (∀ u, A u = false → s'.core.threads u = s.core.threads u ∧
            ofThread (groupStep env i (part x) s.core).2 (env.tid u) = []) ∧
          (∀ t', Choice.group t = .group t' → A = part (here (s.core.threads t')) ∧
            A = s.core.atSite (s.core.threads t').dyn (s.core.threads t').pc) ∧
          Runs env prog M dec th₀ part (tr ++ (groupStep env i (part x) s.core).2) s'.core (extend o k A rv)
            (fun t => if A t then k t + 1 else k t) := by
      intro rv h1 h2 h3 h4 h5
      have hpast : ∀ y u, (Past prog M dec th₀ (extend o k (part x) rv) (fun u => if part x u = true then k u + 1 else k u) y u ↔
          Past prog M dec th₀ o k y u ∨ (part x u = true ∧ x = y)) := by
        intro y u
        rw [past_extend (hN u) fun hu => (run_part u hu).1]
        exact or_congr_right ⟨fun ⟨a, b⟩ => ⟨a, (run_part u a).2.symm.trans b⟩, fun ⟨a, b⟩ => ⟨a, (run_part u a).2.trans b⟩⟩
      refine ⟨part x, rv, h3, h4, fun t' ht' => ?_, h1, h2, lane' (part x) rv h3 h4, ?_, ?_⟩
      · cases ht'; rw [hx', hd, hpc]; exact ⟨rfl, hact.symm⟩
      · intro y hy u v hu hv hp
        rw [hpast] at hp ⊢
        rcases hp with hp | ⟨-, rfl⟩
        · exact .inl (h.together y hy u v hu hv hp)
        · exact .inr ⟨hv, rfl⟩
      · intro y u hu hp b r op args hsy
        have hy : Meeting prog y := by simp only [Meeting, classAt, hsy, Instr.cls]
        rw [hpast] at hp
        rcases hp with hp | ⟨-, rfl⟩
        · exact (h.agreed y u hu hp).extend hm hy (fun v hv => h.together y hy u v hu hv hp) b r op args hsy
        · refine ⟨k, s.core.threads, fun v hv => (pass' v hv).congr fun i hi => (extend_old hi).symm, fun v hv => ?_⟩
          rw [h5 b r op args hsy v hv]
          simp [extend, hv]
    cases i <;> try cases hcls
    · -- a collective
      rename_i r op args
      have hev := hm.eval x b r op args hsite o k s.core.threads pass'
      have hargs : ∀ u, part x u = true → ∃ vs, (s.core.threads u).getAll args = .ok vs := by
        intro u hu
        obtain ⟨hru, hu'⟩ := run_part u hu
        obtain ⟨r', hF⟩ := next u 0 hru
        have hsu : siteAt prog (s.core.threads u).dyn.label (s.core.threads u).pc = some (.instr b (.group r op args)) := by
          rw [show (s.core.threads u).dyn = x.1 from congrArg Prod.fst hu',
            show (s.core.threads u).pc = x.2 from congrArg Prod.snd hu']
          exact hsite
        unfold laneF at hF
        rw [hru, hsu] at hF
        simp only at hF
        split at hF
        · cases hF
        · rename_i vs hvs; exact ⟨vs, hvs⟩
      let rv : Fin n → Oracle := fun u => if hu : part x u = true then Classical.choose (hev u hu) else 0
      have hrv : ∀ u, part x u = true →
          groupEval op (part x) (fun v => operands args (s.core.threads v)) u = .ok (dec u r (rv u)) := by
        intro u hu
        simp only [rv, hu, dite_true]
        exact Classical.choose_spec (hev u hu)
      have none_ub : ∀ {α : Type} (f : Fin n → Res α), (∀ u, part x u = true → ∃ a, f u = .ok a) →
          firstUb f (lanes (part x)) = none := by
        intro α f hf
        unfold firstUb
        rw [List.findSome?_eq_none_iff]
        intro u hu
        obtain ⟨a, ha⟩ := hf u (mem_lanes.mp hu)
        rw [ha]; rfl
      have e1 := none_ub _ hargs
      have e2 := none_ub (groupEval op (part x) fun v => operands args (s.core.threads v)) fun u hu => ⟨_, hrv u hu⟩
      let after : Fin n → Thread := fun u =>
        if part x u = true then
          (s.core.threads u).def_ r
            ((groupEval op (part x) (fun v => operands args (s.core.threads v)) u).getD (.scalar .poison))
        else s.core.threads u
      have hstep : groupStep env (.group r op args) (part x) s.core = ({ s.core with threads := after }, []) := by
        simp only [groupStep, e1]
        simp only [show (fun u => ((s.core.threads u).getAll args).getD []) =
          fun v => operands args (s.core.threads v) from rfl, e2]
        rfl
      rw [hstep] at hc
      refine finish rv (by rw [hc]; exact h.defined) (by rw [hc]; exact h.shape) (fun u hu => ?_) (fun u hu => ?_)
        (fun b' r' op' args' hs' u hu => ?_)
      · obtain ⟨hru, hu'⟩ := run_part u hu
        obtain ⟨vs, hvs⟩ := hargs u hu
        have hsu : siteAt prog (s.core.threads u).dyn.label (s.core.threads u).pc = some (.instr b (.group r op args)) := by
          rw [show (s.core.threads u).dyn = x.1 from congrArg Prod.fst hu',
            show (s.core.threads u).pc = x.2 from congrArg Prod.snd hu']
          exact hsite
        unfold laneF
        rw [hru, hsu, hc, hstep]
        simp only [after, hvs, hu, ite_true, hrv u hu, Res.getD, ofThread, List.filter_nil, List.map_nil]
      · rw [hc, hstep]; simp [after, hu, ofThread]
      · rw [hsite] at hs'; cases hs'; exact hrv u hu
    · -- a control barrier
      rename_i e m sem
      have hok : ¬ ((env.needsAll e && s.core.missing (part x)) = true) := by
        intro hbad
        rw [Bool.and_eq_true] at hbad
        have hall := hm.full x b e m sem hsite hbad.1 t
        have h2 := hbad.2
        simp only [Core.missing, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h2
        obtain ⟨u, -, -, hu⟩ := h2
        rw [hall u part_t] at hu; cases hu
      let after : Fin n → Thread := fun u =>
        if part x u = true then { s.core.threads u with pc := (s.core.threads u).pc + 1, po := (s.core.threads u).po + 1 }
        else s.core.threads u
      have hstep : groupStep env (.controlBarrier e m sem) (part x) s.core =
          ({ s.core with threads := after, barriers := s.core.barriers + 1 },
            (lanes (part x)).map fun (u : Fin n) =>
              Emit.mk (env.tid u) (s.core.threads u).po (.controlBarrier s.core.barriers e) m sem false) := by
        simp only [groupStep]; exact ite_eq_right hok
      rw [hstep] at hc
      refine finish (fun _ => 0) (by rw [hc]; exact h.defined) (by rw [hc]; exact h.shape) (fun u hu => ?_)
        (fun u hu => ?_) (fun b' r' op' args' hs' => by rw [hsite] at hs'; cases hs')
      · obtain ⟨hru, hu'⟩ := run_part u hu
        have hsu : siteAt prog (s.core.threads u).dyn.label (s.core.threads u).pc =
            some (.instr b (.controlBarrier e m sem)) := by
          rw [show (s.core.threads u).dyn = x.1 from congrArg Prod.fst hu',
            show (s.core.threads u).pc = x.2 from congrArg Prod.snd hu']
          exact hsite
        have hev := ofThread_barrier (env := env) (part x) (fun u => (s.core.threads u).po)
          (.controlBarrier s.core.barriers e) m sem u
        unfold laneF
        rw [hru, hsu, hc, hstep]
        simp only [after, hu, ite_true] at hev ⊢
        rw [hev]; simp only [hru]; rfl
      · have hev := ofThread_barrier (env := env) (part x) (fun u => (s.core.threads u).po)
          (.controlBarrier s.core.barriers e) m sem u
        rw [hc, hstep]
        simp only [after, hu, Bool.false_eq_true, ite_false] at hev ⊢
        exact ⟨trivial, hev⟩

/-- **A subgroup execution with free memory is a run of each lane, and the lanes agree on the results of
collectives.** It is never undefined. -/
theorem subgroup_runs (hf : env.memMode = .free) {s s' : State n} (hm : Meets env prog M dec s.core.threads part)
    (hM : SameShape s.core.mem M) (hub : s.core.ub = none) {tr : List Emit}
    (h : Simt.Exec SSO env prog s tr s') :
    ∃ o k, Runs env prog M dec s.core.threads part tr s'.core o k := by
  induction h with
  | nil => exact ⟨fun _ _ => 0, fun _ => 0, hub, hM, fun _ => rfl,
      fun _ _ _ _ _ _ ⟨_, _, h, _⟩ => absurd h (Nat.not_lt_zero _),
      fun _ _ _ ⟨_, _, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | snoc c _ hs ih => obtain ⟨o, k, h⟩ := ih; obtain ⟨_, _, -, -, -, h'⟩ := h.step hm hf hs; exact ⟨_, _, h'⟩

/-- **Lanes that meet are safe under every subgroup model.** -/
theorem Meets.safe (hf : env.memMode = .free) {s : State n} (hm : Meets env prog M dec s.core.threads part)
    (hM : SameShape s.core.mem M) (hub : s.core.ub = none) (pol : SimtStepPolicy) : Safe pol env prog s :=
  safe_of_safe_sso (fun _ _ h => let ⟨_, _, hr⟩ := subgroup_runs hf hm hM hub h; hr.defined) pol

/-- In an execution to the end every lane has made its whole run, and all collectives agree. -/
theorem Runs.complete (hm : Meets env prog M dec th₀ part) {tr : List Emit} {c : Core n}
    {o : Fin n → Nat → Oracle} {k : Fin n → Nat} (h : Runs env prog M dec th₀ part tr c o k) (hd : c.done) :
    (∀ t K r, laneN prog M (dec t) (o t) K (th₀ t) = some r → r.1.running = false →
      r = (c.threads t, (ofThread tr (env.tid t)).map erase)) ∧
    ∀ x t, part x t = true → Meeting prog x → Agreed prog M dec th₀ part o x := by
  refine ⟨fun t K r hr hf => ?_, fun x t ht hx => ?_⟩
  · rcases laneN_final hr hf (h.lane t) with h1 | h1
    · have := h1.2; simp only [hd t] at this; cases this
    · exact h1.2.symm
  · obtain ⟨j, th, hp⟩ := hm.reaches t (o t) x hx ht
    refine h.agreed x t ht ⟨j, th, ?_, hp⟩
    obtain ⟨⟨es, hj⟩, hrun, -⟩ := hp
    rcases laneN_final (h.lane t) (hd t) hj with h1 | h1
    · exact h1.1
    · have := h1.2; cases this; rw [hd t] at hrun; cases hrun

/-! ## Paths that do not depend on the loads -/

end

/-- `laneN` together with the meeting points of the lane, last first, each with the number of the step there. -/
def laneTrail (prog : Prog) (M : Mem) (dec : Results) (o : Nat → Oracle) :
    Nat → Thread → Option (Thread × List LaneEvent × List ((Dyn × Nat) × Nat))
  | 0, th => some (th, [], [])
  | k + 1, th => match laneTrail prog M dec o k th with
    | none => none
    | some (th', es, l) => match laneF prog M dec (o k) th' with
      | none => none
      | some (th'', es') => some (th'', es ++ es', if Meeting prog (here th') then (here th', k) :: l else l)

/-- Is the lane still running after `K` steps, what events has it made, and where has it met other lanes. -/
def laneRows (prog : Prog) (M : Mem) (dec : Results) (o : Nat → Oracle) (K : Nat) (th : Thread) :
    Option (Bool × List LaneEvent × List ((Dyn × Nat) × Nat)) :=
  (laneTrail prog M dec o K th).map fun r => (r.1.running, r.2.1, r.2.2.reverse)

theorem laneTrail_spec {o : Nat → Oracle} {th : Thread} : ∀ {K : Nat}
    {r : Thread × List LaneEvent × List ((Dyn × Nat) × Nat)}, laneTrail prog M dec o K th = some r →
    laneN prog M dec o K th = some (r.1, r.2.1) ∧
      ∀ x k, (x, k) ∈ r.2.2 ↔ k < K ∧ Meeting prog x ∧ ∃ r', laneN prog M dec o k th = some r' ∧ here r'.1 = x
  | 0, r, h => by cases h; exact ⟨rfl, fun x k => by simp⟩
  | K + 1, r, h => by
    simp only [laneTrail] at h
    split at h
    · cases h
    · rename_i th' es l h1
      obtain ⟨g2, g3⟩ := laneTrail_spec h1
      split at h
      · cases h
      · rename_i th'' es' h2
        cases h
        refine ⟨by simp only [laneN, g2, h2], fun x k => ?_⟩
        have new : (∃ r', laneN prog M dec o K th = some r' ∧ here r'.1 = x) ↔ here th' = x :=
          ⟨fun ⟨r', h3, h4⟩ => by rw [g2] at h3; cases h3; exact h4, fun h => ⟨_, g2, h⟩⟩
        have old := g3 x k
        simp only at old
        split
        · rename_i hm
          rw [List.mem_cons, old, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨h3, h4⟩)
            · exact ⟨by omega, hm, new.2 rfl⟩
            · exact ⟨by omega, h4⟩
          · rintro ⟨h3, h4, h5⟩
            rcases Nat.lt_or_ge k K with hx | hx
            · exact .inr ⟨hx, h4, h5⟩
            · obtain rfl : k = K := by omega
              exact .inl ⟨(new.1 h5).symm, rfl⟩
        · rename_i hm
          rw [old]
          constructor
          · rintro ⟨h3, h4⟩; exact ⟨by omega, h4⟩
          · rintro ⟨h3, h4, h5⟩
            rcases Nat.lt_or_ge k K with hx | hx
            · exact ⟨hx, h4, h5⟩
            · obtain rfl : k = K := by omega
              rw [new.1 h5] at hm; exact absurd h4 hm

/-- What a finished run says about `laneN`: `l` has the meeting points of the lane and when it is there. -/
theorem laneRows_spec {o : Nat → Oracle} {th : Thread} {K : Nat} {es : List LaneEvent} {l : List ((Dyn × Nat) × Nat)}
    (h : laneRows prog M dec o K th = some (false, es, l)) :
    (∃ th', laneN prog M dec o K th = some (th', es) ∧ th'.running = false) ∧
      ∀ x j, Meeting prog x → ((x, j) ∈ l ↔ ∃ th', Passes prog M dec o th x j th') := by
  simp only [laneRows, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r, h1, h2, rfl, rfl⟩ := h
  obtain ⟨g2, g3⟩ := laneTrail_spec h1
  refine ⟨⟨r.1, g2, h2⟩, fun x j hx => ?_⟩
  rw [List.mem_reverse, g3]
  constructor
  · rintro ⟨h3, -, r', h4, h5⟩
    exact ⟨r'.1, ⟨r'.2, h4⟩, laneN_running h4 g2 h3, h5⟩
  · rintro ⟨th', ⟨es', h3⟩, h4, h5⟩
    rcases laneN_final g2 h2 h3 with h6 | h6
    · exact ⟨h6.1, hx, _, h3, h5⟩
    · have := h6.2; cases this; rw [h2] at h4; cases h4

/-- Does a lane with the meeting points `l` come to `x`? -/
def visits (l : List ((Dyn × Nat) × Nat)) (x : Dyn × Nat) : Bool := l.any fun y => decide (y.1 = x)

theorem visits_iff {l : List ((Dyn × Nat) × Nat)} {x : Dyn × Nat} : visits l x = true ↔ ∃ j, (x, j) ∈ l := by
  simp only [visits, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y.2, h2 ▸ h1⟩, fun ⟨j, h⟩ => ⟨_, h, rfl⟩⟩

/-- A finite check on the meeting points of the lanes: each lane comes there once, and barriers that need all lanes
are on every lane's path. -/
def rowsOk (env : Env) (prog : Prog) (rows : Fin n → List ((Dyn × Nat) × Nat)) : Bool :=
  (List.finRange n).all fun t => decide ((rows t).map (·.1)).Nodup &&
    (rows t).all fun x => match siteAt prog x.1.1.label x.1.2 with
      | some (.instr _ (.controlBarrier e _ _)) => !env.needsAll e || (List.finRange n).all fun u => visits (rows u) x.1
      | _ => true

/-- **The hypotheses of `subgroup_runs` for lanes with fixed paths**: lane `t` finishes after `K t` steps and
meets others at `rows t`, whatever it loads. -/
theorem Meets.of_rows {dec : Fin n → Results} {th₀ : Fin n → Thread} {K : Fin n → Nat}
    {rows : Fin n → List ((Dyn × Nat) × Nat)}
    (hr : ∀ t o, ∃ es, laneRows prog M (dec t) o (K t) (th₀ t) = some (false, es, rows t))
    (hok : rowsOk env prog rows = true)
    (heval : ∀ x b r op args, siteAt prog x.1.label x.2 = some (.instr b (.group r op args)) →
      ∀ (o : Fin n → Nat → Oracle) (j : Fin n → Nat) (ths : Fin n → Thread),
      (∀ t, visits (rows t) x = true → (x, j t) ∈ rows t ∧ Passes prog M (dec t) (o t) (th₀ t) x (j t) (ths t)) →
      ∀ t, visits (rows t) x = true → ∃ rv, groupEval op (fun u => visits (rows u) x) (fun u => operands args (ths u)) t =
        .ok (dec t r rv)) :
    Meets env prog M dec th₀ (fun x t => visits (rows t) x) := by
  have run : ∀ t o, (∃ r, laneN prog M (dec t) o (K t) (th₀ t) = some r ∧ r.1.running = false) ∧
      ∀ x j, Meeting prog x → ((x, j) ∈ rows t ↔ ∃ th', Passes prog M (dec t) o (th₀ t) x j th') := by
    intro t o
    obtain ⟨es, h⟩ := hr t o
    obtain ⟨⟨th', h2, h3⟩, h4⟩ := laneRows_spec h
    exact ⟨⟨_, h2, h3⟩, h4⟩
  simp only [rowsOk, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨fun t o => ⟨K t, (run t o).1⟩, fun t o x j th hx hp => ?_, fun t o x hx hp => ?_,
    fun t o x j j' th th' hx hp hp' => ?_, fun x b e m s hs hn t u ht => ?_, fun x b r op args hs o j ths h t ht => ?_⟩
  · exact visits_iff.2 ⟨j, ((run t o).2 x j hx).2 ⟨th, hp⟩⟩
  · obtain ⟨j, hj⟩ := visits_iff.1 hp
    exact ⟨j, ((run t o).2 x j hx).1 hj⟩
  · have key : ∀ {l : List ((Dyn × Nat) × Nat)}, (l.map (·.1)).Nodup → (x, j) ∈ l → (x, j') ∈ l → j = j' := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons a l ih =>
        intro hnd h1 h2
        rw [List.map_cons, List.nodup_cons] at hnd
        have mem : ∀ {j}, (x, j) ∈ l → x ∈ l.map (·.1) := fun h => List.mem_map_of_mem (f := (·.1)) h
        rcases List.mem_cons.mp h1 with e1 | m1 <;> rcases List.mem_cons.mp h2 with e2 | m2
        · exact congrArg Prod.snd (e1.trans e2.symm)
        · exact absurd (mem m2) (by rw [← e1] at hnd; exact hnd.1)
        · exact absurd (mem m1) (by rw [← e2] at hnd; exact hnd.1)
        · exact ih hnd.2 m1 m2
    exact key (hok t).1 (((run t o).2 x j hx).2 ⟨th, hp⟩) (((run t o).2 x j' hx).2 ⟨th', hp'⟩)
  · obtain ⟨j, hj⟩ := visits_iff.1 ht
    have h1 := (hok t).2 _ hj
    simp only [hs, hn, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h1
    exact h1 u
  · have hx : Meeting prog x := by simp only [Meeting, classAt, hs, Instr.cls]
    exact heval x b r op args hs o j ths (fun t ht => ⟨((run t (o t)).2 x _ hx).2 ⟨_, h t ht⟩, h t ht⟩) t ht

/-- The only subgroup instructions are control barriers. -/
def noCollectives (prog : Prog) : Bool := prog.blocks.all fun b => b.body.all fun
  | .group .. => false
  | _ => true

/-- `Meets.of_rows` for programs without collectives. -/
theorem Meets.of_rows_barriers {dec : Fin n → Results} {th₀ : Fin n → Thread} {K : Fin n → Nat}
    {rows : Fin n → List ((Dyn × Nat) × Nat)} (hp : noCollectives prog = true)
    (hr : ∀ t o, ∃ es, laneRows prog M (dec t) o (K t) (th₀ t) = some (false, es, rows t))
    (hok : rowsOk env prog rows = true) : Meets env prog M dec th₀ (fun x t => visits (rows t) x) :=
  .of_rows hr hok fun x b r op args hs => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hp b (siteAt_mem hs).1) _ (siteAt_mem hs).2
    cases h

#leanspv_verify_axioms subgroup_runs
#leanspv_verify_axioms Meets.of_rows

end LeanSpv.Vulkan
