import LeanSpv.Vulkan.Trace

/-!
# Subgroups with free memory are independent lanes (`LeanSpv.Vulkan.LaneRun`)

In `MemMode.free` a load returns the oracle's value whatever the other lanes did, and shared memory
matters only through its extent. For a program whose only subgroup instructions are control barriers, a
subgroup execution is therefore one run of each lane: `free_lanes`. A lane's run is the function `laneN`
of its oracle, so everything a straight-line kernel can do is one symbolic evaluation, and
`free_safe` derives `Safe` from it, provided that the lanes pass the same program points: barriers in
control flow that is not uniform are undefined.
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

def bufShape (b : Buffer) : StorageClass × Nat × Nat := (b.sc, b.binding, b.bytes.length)

/-- The same buffers with the same extents. -/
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

/-- Whether a pointer may be dereferenced depends on the extent only. -/
theorem resolve_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) :
    (∃ r, m.resolve p = .ub r ∧ m'.resolve p = .ub r) ∨
      ∃ b b', m.resolve p = .ok b ∧ m'.resolve p = .ok b' := by
  have hf := at_shape h p
  unfold Mem.resolve
  cases h1 : m.at? p <;> cases h2 : m'.at? p <;> rw [h1, h2] at hf <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, bufShape,
      Prod.mk.injEq] at hf
  · exact .inl ⟨_, rfl, rfl⟩
  · obtain ⟨-, -, h4⟩ := hf
    simp only [h4]
    split
    · exact .inl ⟨_, rfl, rfl⟩
    · split
      · exact .inr ⟨_, _, rfl, rfl⟩
      · exact .inl ⟨_, rfl, rfl⟩

theorem set_shape (m : Mem) (p : Ptr) (v : BitVec 64) : SameShape (m.set p v) m := by
  unfold SameShape Mem.set
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp]
  split <;> simp [bufShape, Buffer.store, splice_length]

theorem write_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) (v : BitVec 64) :
    (∃ r, m.write p v = .ub r ∧ m'.write p v = .ub r) ∨
      ∃ n n', m.write p v = .ok n ∧ m'.write p v = .ok n' ∧ SameShape n m ∧ SameShape n' m' := by
  unfold Mem.write
  rcases resolve_shape h p with ⟨r, h1, h2⟩ | ⟨b, b', h1, h2⟩
  · exact .inl ⟨r, by simp [h1], by simp [h2]⟩
  · exact .inr ⟨_, _, by simp only [h1]; rfl, by simp only [h2]; rfl, set_shape .., set_shape ..⟩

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
  · rcases resolve_shape h p with ⟨r, h1, h2⟩ | ⟨b, b', h1, h2⟩ <;> simp [h1, h2]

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

/-- One step of a running lane with oracle value `rv`, in memory of the extent of `M`. -/
def laneF (prog : Prog) (M : Mem) (rv : Oracle) (th : Thread) : Option (Thread × List LaneEvent) :=
  match th.running, siteAt prog th.dyn.label th.pc with
  | false, _ => none
  | true, some (.instr _ (.controlBarrier x m s)) =>
    some ({ th with pc := th.pc + 1, po := th.po + 1 }, [⟨.controlBarrier 0 x, m, s, false⟩])
  | true, some (.instr _ (.group ..)) => none
  | true, _ => match laneExec prog .free rv th M with
    | .ub _ => none
    | .ok (th', _, evs) => some ({ th' with po := th'.po + evs.length }, evs.map laneEvent)

/-- `k` steps; step `j` has the oracle value `o j`. -/
def laneN (prog : Prog) (M : Mem) (o : Nat → Oracle) : Nat → Thread → Option (Thread × List LaneEvent)
  | 0, th => some (th, [])
  | k + 1, th => match laneN prog M o k th with
    | none => none
    | some (th', es) => match laneF prog M (o k) th' with
      | none => none
      | some (th'', es') => some (th'', es ++ es')

variable {prog : Prog} {M : Mem}

theorem laneN_congr {o o' : Nat → Oracle} : ∀ {k : Nat} {th : Thread}, (∀ j, j < k → o j = o' j) →
    laneN prog M o k th = laneN prog M o' k th
  | 0, _, _ => rfl
  | k + 1, th, h => by
    simp only [laneN, laneN_congr (k := k) fun j hj => h j (by omega), h k (by omega)]

theorem laneN_some_of_le {o : Nat → Oracle} {th : Thread} {k K : Nat} (hk : k ≤ K)
    (h : (laneN prog M o K th).isSome) : (laneN prog M o k th).isSome := by
  induction K with
  | zero => obtain rfl : k = 0 := by omega
            exact h
  | succ K ih =>
    rcases Nat.lt_or_ge k (K + 1) with hx | hx
    · refine ih (by omega) ?_
      simp only [laneN] at h
      cases hN : laneN prog M o K th <;> simp_all
    · obtain rfl : k = K + 1 := by omega
      exact h

theorem laneF_running {rv : Oracle} {th : Thread} (h : (laneF prog M rv th).isSome) :
    th.running = true := by
  unfold laneF at h
  cases hr : th.running
  · rw [hr] at h; simp at h
  · rfl

/-- A lane that finishes after `K` steps is running before, and takes no other number of steps. -/
theorem laneN_final {o : Nat → Oracle} {th th' : Thread} {es : List LaneEvent} {k K : Nat}
    (hK : ∀ o, ∃ r, laneN prog M o K th = some r ∧ r.1.running = false)
    (h : laneN prog M o k th = some (th', es)) :
    (k < K ∧ th'.running = true) ∨ (k = K ∧ th'.running = false) := by
  obtain ⟨r, hr, hf⟩ := hK o
  rcases Nat.lt_trichotomy k K with hx | hx | hx
  · refine .inl ⟨hx, ?_⟩
    have := laneN_some_of_le (k := k + 1) (by omega) (hr ▸ rfl : (laneN prog M o K th).isSome)
    simp only [laneN, h] at this
    exact laneF_running (rv := o k) (M := M) (prog := prog) (by
      cases hF : laneF prog M (o k) th' <;> simp_all)
  · subst hx
    rw [hr] at h; cases h; exact .inr ⟨rfl, hf⟩
  · have := laneN_some_of_le (k := K + 1) hx (h ▸ rfl : (laneN prog M o k th).isSome)
    simp only [laneN, hr] at this
    have := laneF_running (rv := o K) (M := M) (prog := prog) (th := r.1) (by
      cases hF : laneF prog M (o K) r.1 <;> simp_all)
    rw [hf] at this; cases this

/-! ## Projection -/

/-- The only subgroup instructions are control barriers. -/
def onlyBarriers (prog : Prog) : Bool := prog.blocks.all fun b => b.body.all fun
  | .group .. => false
  | _ => true

theorem no_group (h : onlyBarriers prog = true) {l : Id} {pc : Nat} {b : Block Instr} {r : Id}
    {op : GroupInstr} {args : List Id} : siteAt prog l pc ≠ some (.instr b (.group r op args)) := by
  intro hs
  have hm := siteAt_mem hs
  have := List.all_eq_true.mp (List.all_eq_true.mp h b hm.1) _ hm.2
  cases this

variable {n : Nat} {env : Env}

theorem step_ub {s s' : State n} {ev : List Emit} {pol : SimtStepPolicy} {c : Choice n}
    (h : step pol env prog s c = some (s', ev)) : s.core.ub = none := by
  cases c <;> simp only [step] at h <;> split at h <;> try cases h
  all_goals
    rename_i hen
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hen
    first
      | exact hen.1.1
      | exact hen.1.1.1
      | exact hen.1.1.1.1
      | exact hen.1.1.1.1.1

/-- What is known of a subgroup reached from `s`: memory has kept its extent, and lane `t` has made
`k` steps with oracle `o`. -/
structure Lanes (env : Env) (prog : Prog) (M : Mem) (s : State n) (tr : List Emit) (s' : State n) : Prop where
  shape : SameShape s'.core.mem M
  lane : ∀ t, ∃ o k, laneN prog M o k (s.core.threads t) =
    some (s'.core.threads t, (ofThread tr (env.tid t)).map erase)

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

/-- A lane step that is not undefined is one step of `laneF`, and concerns no other lane. -/
theorem laneStep_free (hg : onlyBarriers prog = true) (hm : env.memMode = .free) {c : Core n}
    (hM : SameShape c.mem M) {t : Fin n} (hr : (c.threads t).running = true) {rv : Oracle}
    (hub : (laneStep env prog t rv c).1.ub = none) :
    SameShape (laneStep env prog t rv c).1.mem M ∧
    laneF prog M rv (c.threads t) = some ((laneStep env prog t rv c).1.threads t,
      (ofThread (laneStep env prog t rv c).2 (env.tid t)).map erase) ∧
    ∀ u, u ≠ t → (laneStep env prog t rv c).1.threads u = c.threads u ∧
      ofThread (laneStep env prog t rv c).2 (env.tid u) = [] := by
  have hx := laneExec_free (prog := prog) hM rv (c.threads t)
  -- the lane is not at a subgroup instruction, where `laneExec` is undefined
  have key : ∀ {r}, laneExec prog .free rv (c.threads t) c.mem = .ok r →
      laneF prog M rv (c.threads t) = match laneExec prog .free rv (c.threads t) M with
        | .ub _ => none
        | .ok (th', _, evs) => some ({ th' with po := th'.po + evs.length }, evs.map laneEvent) := by
    intro r hok
    unfold laneF
    rw [hr]
    split
    · contradiction
    · rename_i hsite; unfold laneExec at hok; rw [hsite] at hok; cases hok
    · rename_i hsite; exact absurd hsite (no_group hg)
    · rfl
  unfold laneStep at hub ⊢
  rw [hm] at hub ⊢
  split at hub
  · cases hub
  · rename_i th mem evs hok
    rw [hok] at hx
    simp only
    cases hM' : laneExec prog .free rv (c.threads t) M with
    | ub r => rw [hM'] at hx; cases hx
    | ok a =>
      obtain ⟨a1, a2, a3⟩ := a
      rw [hM'] at hx
      obtain ⟨h1, h2, h3, -⟩ := hx
      simp only at h1 h2 h3
      subst h1 h2
      refine ⟨h3.trans hM, ?_, fun u hu => ⟨by simp [setLane, hu], ?_⟩⟩
      · rw [key hok, hM', ofThread_emits, ite_eq_left rfl, erase_emits t _ (laneExec_kind hok)]
        simp [setLane]
      · rw [ofThread_emits, ite_eq_right hu]

/-- A step that is not undefined advances the lanes that take part by one step of `laneF`. -/
theorem Lanes.step (hg : onlyBarriers prog = true) (hm : env.memMode = .free) {s s' s'' : State n}
    {tr ev : List Emit} {c : Choice n} (h : Lanes env prog M s tr s')
    (hs : Simt.step SSO env prog s' c = some (s'', ev)) (hub : s''.core.ub = none) :
    Lanes env prog M s (tr ++ ev) s'' := by
  -- it is enough to describe the step of each lane
  suffices SameShape s''.core.mem M ∧ ∀ t,
      (s''.core.threads t = s'.core.threads t ∧ ofThread ev (env.tid t) = []) ∨
      ∃ rv, laneF prog M rv (s'.core.threads t) =
        some (s''.core.threads t, (ofThread ev (env.tid t)).map erase) by
    refine ⟨this.1, fun t => ?_⟩
    obtain ⟨o, k, hk⟩ := h.lane t
    rcases this.2 t with ⟨h1, h2⟩ | ⟨rv, h1⟩
    · exact ⟨o, k, by rw [hk, h1, ofThread_append, h2, List.append_nil]⟩
    · refine ⟨fun j => if j = k then rv else o j, k + 1, ?_⟩
      rw [laneN, laneN_congr (o' := o) (fun j hj => by simp [Nat.ne_of_lt hj]), hk]
      simp only [ite_true, h1]
      rw [ofThread_append, List.map_append]
  rcases sso_step hs with ⟨t, rv, -, hr, hc, rfl⟩ | ⟨t, b, i, -, hcls, hsite, hc, rfl⟩
  · rw [hc] at hub ⊢
    obtain ⟨h1, h2, h3⟩ := laneStep_free hg hm h.shape hr hub
    refine ⟨h1, fun u => ?_⟩
    by_cases hu : u = t
    · subst hu; exact .inr ⟨rv, h2⟩
    · exact .inl (h3 u hu)
  · cases i <;> try cases hcls
    · exact absurd hsite (no_group hg)
    · rename_i x m sem
      rw [hc] at hub ⊢
      simp only [groupStep] at hub ⊢
      split at hub
      · cases hub
      rename_i hall
      rw [ite_eq_right hall]
      refine ⟨h.shape, fun u => ?_⟩
      generalize hact : s'.core.atSite (s'.core.threads t).dyn (s'.core.threads t).pc = act
      have hev := ofThread_barrier (env := env) act (fun u => (s'.core.threads u).po)
        (.controlBarrier s'.core.barriers x) m sem u
      by_cases ha : act u = true
      · refine .inr ⟨0, ?_⟩
        have ha' := ha
        rw [← hact] at ha'
        simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq] at ha'
        rw [hev, ite_eq_left ha]
        simp only [ha, ite_true]
        unfold laneF
        rw [ha'.1.1, ha'.1.2, ha'.2, hsite]
        rfl
      · exact .inl ⟨by simp [ha], by rw [hev, ite_eq_right ha]⟩

/-- **A subgroup execution with free memory is a run of each lane.** -/
theorem free_lanes (hg : onlyBarriers prog = true) (hm : env.memMode = .free) {s s' : State n}
    {tr : List Emit} (h : Simt.Exec SSO env prog s tr s') (hM : SameShape s.core.mem M)
    (hub : s'.core.ub = none) : Lanes env prog M s tr s' := by
  induction h with
  | nil => exact ⟨hM, fun t => ⟨fun _ => 0, 0, rfl⟩⟩
  | snoc c _ hs ih => exact (ih (step_ub hs)).step hg hm hs hub

/-! ## Uniform control flow -/

theorem laneF_follows {rv : Oracle} {th : Thread} {r : Thread × List LaneEvent}
    (h : laneF prog M rv th = some r) : th.follows r.1 := by
  unfold laneF at h
  split at h
  · cases h
  · cases h; exact follows_next rfl rfl rfl rfl rfl
  · cases h
  · split at h
    · cases h
    · rename_i hx; cases h; exact follows_po (laneExec_follows hx) _

/-- A lane that cannot reach a dynamic block does not reach it later in its run. -/
theorem laneN_gone {d : Dyn} {o : Nat → Oracle} {th : Thread} {k : Nat} : ∀ {j : Nat}, k ≤ j →
    ∀ {r r' : Thread × List LaneEvent}, laneN prog M o k th = some r → laneN prog M o j th = some r' →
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

/-- The program points of the first `K` steps, with the lane state after them. -/
def laneRows (prog : Prog) (M : Mem) (o : Nat → Oracle) : Nat → Thread → Option (Thread × List (Dyn × Nat))
  | 0, th => some (th, [])
  | k + 1, th => match laneRows prog M o k th with
    | none => none
    | some (th', l) => match laneF prog M (o k) th' with
      | none => none
      | some (th'', _) => some (th'', l ++ [(th'.dyn, th'.pc)])

theorem laneRows_spec {o : Nat → Oracle} {th : Thread} : ∀ {K : Nat} {r : Thread × List (Dyn × Nat)},
    laneRows prog M o K th = some r → r.2.length = K ∧ (laneN prog M o K th).map (·.1) = some r.1 ∧
      ∀ k, k < K → ∀ r', laneN prog M o k th = some r' → r.2[k]? = some (r'.1.dyn, r'.1.pc)
  | 0, r, h => by cases h; exact ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | K + 1, r, h => by
    simp only [laneRows] at h
    split at h
    · cases h
    · rename_i th' l h1
      obtain ⟨g1, g2, g3⟩ := laneRows_spec h1
      have g1 : l.length = K := g1
      split at h
      · cases h
      · rename_i th'' es h2
        cases h
        simp only [Option.map_eq_some_iff] at g2
        obtain ⟨⟨a, b⟩, g2, rfl⟩ := g2
        refine ⟨by simp [g1], by simp [laneN, g2, h2], fun k hk r' hr' => ?_⟩
        rcases Nat.lt_or_ge k K with hx | hx
        · rw [List.getElem?_append_left (by omega)]; exact g3 k hx r' hr'
        · obtain rfl : k = K := by omega
          rw [g2] at hr'; cases hr'
          rw [List.getElem?_append_right (by omega), g1]; simp

/-- The barriers that need all launched lanes. -/
def IsBarrier (env : Env) (prog : Prog) (x : Dyn × Nat) : Prop := ∃ b e m sem,
  siteAt prog x.1.label x.2 = some (.instr b (.controlBarrier e m sem)) ∧ env.needsAll e = true

/-- Each lane `t` has made `k t` steps, and no lane has passed a barrier before another. -/
structure Tracks (env : Env) (prog : Prog) (M : Mem) (row : Nat → Dyn × Nat) (s s' : State n) (k : Fin n → Nat) :
    Prop where
  lane : ∀ t, ∃ o es, laneN prog M o (k t) (s.core.threads t) = some (s'.core.threads t, es)
  together : ∀ c, IsBarrier env prog (row c) → ∀ t u, c < k t → c < k u

/-- **Lanes that finish without undefined behaviour on their own, along the same program points, do so
together.** If for every oracle each lane finishes after `K` steps, passing the points `row`, then no
execution of the subgroup, under any policy, is undefined. The points must agree, because a barrier that
some invocation does not execute is undefined. -/
theorem free_safe (hg : onlyBarriers prog = true) (hm : env.memMode = .free) {s : State n}
    (hM : SameShape s.core.mem M) (hub : s.core.ub = none)
    {K : Nat} {row : Nat → Dyn × Nat}
    (hK : ∀ t o, ∃ r, laneN prog M o K (s.core.threads t) = some r ∧ r.1.running = false)
    (hrow : ∀ t o k r, k < K → laneN prog M o k (s.core.threads t) = some r → (r.1.dyn, r.1.pc) = row k)
    (pol : SimtStepPolicy) : Safe pol env prog s := by
  refine safe_of_safe_sso (fun tr s' he => ?_) pol
  suffices s'.core.ub = none ∧ SameShape s'.core.mem M ∧ ∃ k, Tracks env prog M row s s' k from this.1
  induction he with
  | nil => exact ⟨hub, hM, fun _ => 0, fun t => ⟨fun _ => 0, [], rfl⟩, fun _ _ _ _ h => h⟩
  | @snoc tr ev s' s'' c hx hs ih =>
    obtain ⟨hub', hM', k, hk⟩ := ih
    -- a running lane has steps left and is at its row
    have here : ∀ t, (s'.core.threads t).running = true → k t < K ∧
        ((s'.core.threads t).dyn, (s'.core.threads t).pc) = row (k t) := by
      intro t hr
      obtain ⟨o, es, h⟩ := hk.lane t
      rcases laneN_final (hK t) h with h1 | h1
      · exact ⟨h1.1, hrow t o _ _ h1.1 h⟩
      · rw [hr] at h1; cases h1.2
    -- advancing the lanes in `A`, one oracle value each
    have advance : ∀ (A : Fin n → Bool), (∀ t, A t = true → ∃ rv es, laneF prog M rv (s'.core.threads t) =
        some (s''.core.threads t, es)) → (∀ t, A t = false → s''.core.threads t = s'.core.threads t) →
        (∀ c, IsBarrier env prog (row c) → ∀ t u, c < (if A t then k t + 1 else k t) →
          c < (if A u then k u + 1 else k u)) →
        ∃ k', Tracks env prog M row s s'' k' := by
      intro A h1 h2 h3
      refine ⟨fun t => if A t then k t + 1 else k t, fun t => ?_, h3⟩
      obtain ⟨o, es, h⟩ := hk.lane t
      cases ha : A t
      · exact ⟨o, es, by simp only [Bool.false_eq_true, ite_false, h, h2 t ha]⟩
      · obtain ⟨rv, es', hF⟩ := h1 t ha
        refine ⟨fun j => if j = k t then rv else o j, es ++ es', ?_⟩
        simp only [ite_true]
        rw [laneN, laneN_congr (o' := o) (fun j hj => by simp [Nat.ne_of_lt hj]), h]
        simp only [ite_true, hF]
    rcases sso_step hs with ⟨t, rv, rfl, hr, hc, -⟩ | ⟨t, b, i, rfl, hcls, hsite, hc, -⟩
    · obtain ⟨hlt, hat⟩ := here t hr
      have hnb : ¬ classAt prog (s'.core.threads t).dyn.label (s'.core.threads t).pc = .subgroup := by
        intro hcl
        simp only [Simt.step] at hs
        simp [hcl, SimtStepPolicy.mode, Mode.laneOk] at hs
      have hub'' : (laneStep env prog t rv s'.core).1.ub = none := by
        -- run on with this step's oracle value
        obtain ⟨o, es, hN⟩ := hk.lane t
        let o' : Nat → Oracle := fun j => if j = k t then rv else o j
        obtain ⟨r, hr', -⟩ := hK t o'
        have h1 := laneN_some_of_le (k := k t + 1) hlt
          (show (laneN prog M o' K (s.core.threads t)).isSome by rw [hr']; rfl)
        rw [laneN, laneN_congr (o' := o) (fun j hj => by simp [o', Nat.ne_of_lt hj]), hN] at h1
        simp only [o', ite_true] at h1
        have hx' := laneExec_free (prog := prog) hM' rv (s'.core.threads t)
        unfold laneStep
        rw [hm]
        split
        · rename_i r' hu
          exfalso
          rw [hu] at hx'
          cases hM'' : laneExec prog .free rv (s'.core.threads t) M with
          | ok a => rw [hM''] at hx'; cases hx'
          | ub r'' =>
            unfold laneF at h1
            rw [hr] at h1
            split at h1
            · simp at h1
            · rename_i hF
              split at hF
              · cases hF
              · rename_i hx; exact hnb (by simp only [classAt, hx, Instr.cls])
              · cases hF
              · rw [hM''] at hF; cases hF
        · exact hub'
      obtain ⟨h1, h2, h3⟩ := laneStep_free hg hm hM' hr hub''
      rw [← hc] at hub'' h1 h2 h3
      refine ⟨hub'', h1, advance (fun u => u == t) (fun u hu => ?_) (fun u hu => ?_) ?_⟩
      · obtain rfl := beq_iff_eq.mp hu; exact ⟨rv, _, h2⟩
      · exact (h3 u (by simpa using hu)).1
      · intro c hb u v hcu
        have hne : c ≠ k t := by
          rintro rfl
          obtain ⟨b, e, m, sem, hb, -⟩ := hb
          rw [← hat] at hb
          exact hnb (by simp only at hb; simp only [classAt, hb, Instr.cls])
        have hcu' : c < k u := by
          by_cases h : u = t
          · subst h; simp only [beq_self_eq_true, ite_true] at hcu; omega
          · simpa [h] using hcu
        have := hk.together c hb u v hcu'
        split <;> omega
    · cases i <;> try cases hcls
      · exact absurd hsite (no_group hg)
      · rename_i e m sem
        obtain ⟨hr, hal⟩ : (s'.core.threads t).running = true ∧
            s'.core.aligned (s'.core.threads t).dyn (s'.core.threads t).pc = true := by
          simp only [Simt.step] at hs
          split at hs
          · rename_i hen; simp only [Bool.and_eq_true] at hen; exact ⟨hen.1.2, hen.2⟩
          · cases hs
        obtain ⟨hlt, hat⟩ := here t hr
        -- a lane at the barrier is at its row
        have at_row : ∀ u, s'.core.atSite (s'.core.threads t).dyn (s'.core.threads t).pc u = true →
            row (k u) = row (k t) := by
          intro u hu
          simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq] at hu
          rw [← (here u hu.1.1).2, ← hat, hu.1.2, hu.2]
        have bar : env.needsAll e = true → IsBarrier env prog (row (k t)) := fun hn => by
          rw [← hat]; exact ⟨b, e, m, sem, hsite, hn⟩
        have all : env.needsAll e = true → ∀ u,
            s'.core.atSite (s'.core.threads t).dyn (s'.core.threads t).pc u = true := by
          intro hn u
          have hku : k u ≤ k t := Nat.le_of_not_lt fun h => Nat.lt_irrefl _ (hk.together _ (bar hn) u t h)
          obtain ⟨o, es, hN⟩ := hk.lane u
          have hru : (s'.core.threads u).running = true := by
            rcases laneN_final (hK u) hN with h1 | h1
            · exact h1.2
            · omega
          simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const] at hal
          have hau := hal u
          simp only [hru, Bool.not_true, Bool.false_or] at hau
          split at hau
          · rename_i hd
            simp only [beq_iff_eq] at hau
            simp only [Core.atSite, hru, hd, hau, beq_self_eq_true, Bool.and_self]
          · rename_i hd
            exfalso
            obtain ⟨r, hr', -⟩ := hK u o
            obtain ⟨r, hN'⟩ := Option.isSome_iff_exists.mp (laneN_some_of_le (k := k t) (Nat.le_of_lt hlt)
              (show (laneN prog M o K (s.core.threads u)).isSome by rw [hr']; rfl))
            have hgone := laneN_gone hku hN hN' (.inr ⟨hd, by simpa using hau⟩)
            have h2 := hrow u o _ _ hlt hN'
            rw [← hat] at h2
            rcases hgone with h3 | h3
            · rcases laneN_final (hK u) hN' with h4 | h4
              · rw [h3] at h4; cases h4.2
              · omega
            · exact h3.1 (congrArg Prod.fst h2)
        have hok : ¬ ((env.needsAll e && s'.core.missing
            (s'.core.atSite (s'.core.threads t).dyn (s'.core.threads t).pc)) = true) := by
          intro h
          rw [Bool.and_eq_true] at h
          have h2 := h.2
          simp only [Core.missing, all h.1, Bool.not_true, Bool.and_false, List.any_eq_true, Bool.false_eq_true,
            and_false, exists_false] at h2
        simp only [groupStep] at hc
        rw [ite_eq_right hok] at hc
        rw [hc]
        refine ⟨hub', hM', ?_⟩
        refine advance (s'.core.atSite (s'.core.threads t).dyn (s'.core.threads t).pc)
          (fun u hu => ⟨0, [⟨.controlBarrier 0 e, m, sem, false⟩], ?_⟩) (fun u hu => ?_) ?_
        · have ha := hu
          simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq] at ha
          rw [hc]
          simp only [hu, ite_true]
          unfold laneF
          rw [ha.1.1, ha.1.2, ha.2, hsite]
        · rw [hc]; simp only [hu, Bool.false_eq_true, ite_false]
        · intro c hb u v hcu
          by_cases hn : env.needsAll e = true
          · simp only [all hn, ite_true] at hcu ⊢
            rcases Nat.lt_or_ge c (k u) with h | h
            · exact Nat.lt_succ_of_lt (hk.together c hb u v h)
            · refine Nat.lt_of_not_le fun h' => ?_
              have h3 : IsBarrier env prog (row (k v)) := by rw [at_row v (all hn v)]; exact bar hn
              exact Nat.lt_irrefl _ (hk.together _ h3 u v (by omega))
          · have hcu' : c < k u := by
              split at hcu
              · rename_i ha
                have hne : c ≠ k u := by
                  rintro rfl
                  rw [at_row u ha, ← hat] at hb
                  obtain ⟨b', e', m', sem', h1, h2⟩ := hb
                  simp only at h1
                  rw [hsite] at h1
                  cases h1
                  exact hn h2
                omega
              · exact hcu
            have := hk.together c hb u v hcu'
            split <;> omega

#leanspv_verify_axioms free_lanes
#leanspv_verify_axioms free_safe

end LeanSpv.Vulkan
