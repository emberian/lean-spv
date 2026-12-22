import LeanSpv.Vulkan.Trace

/-!
# Subgroups with free memory are independent lanes (`LeanSpv.Vulkan.LaneRun`)

In `MemMode.free` a load returns the oracle's value whatever the other lanes did, and shared memory
matters only through its extent. For a program whose only subgroup instructions are control barriers, a
subgroup execution is therefore one run of each lane: `free_lanes`. A lane's run is the function `laneN`
of its oracle, so everything a straight-line kernel can do is one symbolic evaluation, and
`free_safe` derives `Safe` from it.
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

def bufShape (b : Buffer) : StorageClass × Nat × ElemTy × Nat := (b.sc, b.binding, b.ty, b.cells.length)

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

/-- Whether a pointer may be dereferenced, and which element it names, depends on the extent only. -/
theorem resolve_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) :
    (∃ r, m.resolve p = .ub r ∧ m'.resolve p = .ub r) ∨
      ∃ b b' i, m.resolve p = .ok (b, i) ∧ m'.resolve p = .ok (b', i) := by
  have hf := find_shape (p := p) h
  unfold Mem.resolve
  cases h1 : m.find? (Mem.isAt p) <;> cases h2 : m'.find? (Mem.isAt p) <;> rw [h1, h2] at hf <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, bufShape,
      Prod.mk.injEq] at hf
  · exact .inl ⟨_, rfl, rfl⟩
  · obtain ⟨-, -, h3, h4⟩ := hf
    simp only [h3, h4]
    split
    · exact .inl ⟨_, rfl, rfl⟩
    · split
      · exact .inl ⟨_, rfl, rfl⟩
      · split
        · exact .inr ⟨_, _, _, rfl, rfl⟩
        · exact .inl ⟨_, rfl, rfl⟩

theorem set_shape (m : Mem) (p : Ptr) (i : Nat) (v : BitVec 64) : SameShape (m.set p i v) m := by
  unfold SameShape Mem.set
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp]
  split <;> simp [bufShape]

theorem write_shape {m m' : Mem} (h : SameShape m m') (p : Ptr) (v : BitVec 64) :
    (∃ r, m.write p v = .ub r ∧ m'.write p v = .ub r) ∨
      ∃ n n', m.write p v = .ok n ∧ m'.write p v = .ok n' ∧ SameShape n m ∧ SameShape n' m' := by
  unfold Mem.write
  rcases resolve_shape h p with ⟨r, h1, h2⟩ | ⟨b, b', i, h1, h2⟩
  · exact .inl ⟨r, by simp [h1], by simp [h2]⟩
  · exact .inr ⟨_, _, by simp only [h1]; rfl, by simp only [h2]; rfl, set_shape .., set_shape ..⟩

/-- Two outcomes that differ in the contents of shared memory only. -/
def SameUpTo (m : Mem) : Res (Thread × Mem × Option Proto) → Res (Thread × Mem × Option Proto) → Prop
  | .ub r, .ub r' => r = r'
  | .ok a, .ok b => a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ SameShape a.2.1 m ∧ SameShape b.2.1 m
  | _, _ => False

theorem SameUpTo.bind {α : Type} {m : Mem} (x : Res α) {f g : α → Res (Thread × Mem × Option Proto)}
    (h : ∀ a, SameUpTo m (f a) (g a)) : SameUpTo m (x >>= f) (x >>= g) := by
  cases x with
  | ok a => exact h a
  | ub r => exact rfl

theorem storeCell_free {m m' : Mem} (h : SameShape m m') (th : Thread) (p : Ptr) (v : BitVec 64)
    {f g : Mem × Mem → Res (Thread × Mem × Option Proto)}
    (hk : ∀ a n n', SameShape n m → SameShape n' m → SameUpTo m (f (a, n)) (g (a, n'))) :
    SameUpTo m (storeCell th m p v >>= f) (storeCell th m' p v >>= g) := by
  unfold storeCell
  split
  · cases th.priv.write p v with
    | ok a => exact hk _ _ _ rfl h.symm
    | ub r => exact rfl
  · rcases write_shape h p v with ⟨r, h1, h2⟩ | ⟨n, n', h1, h2, h3, h4⟩
    · rw [h1, h2]; exact rfl
    · rw [h1, h2]; exact hk _ _ _ h3 (h4.trans h.symm)

theorem loadCell_free {m m' : Mem} (h : SameShape m m') (rv : BitVec 64) (th : Thread) (p : Ptr) :
    loadCell .free rv th m p = loadCell .free rv th m' p := by
  unfold loadCell
  split
  · rfl
  · rcases resolve_shape h p with ⟨r, h1, h2⟩ | ⟨b, b', i, h1, h2⟩ <;> simp [h1, h2]

theorem execInstr_free {m m' : Mem} (h : SameShape m m') (rv : BitVec 64) (th : Thread) (i : Instr) :
    SameUpTo m (execInstr .free rv th m i) (execInstr .free rv th m' i) := by
  have keep : ∀ (t : Thread) (e : Option Proto), SameUpTo m (.ok (t, m, e)) (.ok (t, m', e)) :=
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
    have hf := find_shape (p := q) h
    cases h1 : m.find? (Mem.isAt q) <;> cases h2 : m'.find? (Mem.isAt q) <;> rw [h1, h2] at hf <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, bufShape,
        Prod.mk.injEq] at hf
    · exact rfl
    · simp only [Res.ofOption, Res.ok_bind, hf.2.2.1, hf.2.2.2]; exact keep _ _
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

theorem laneExec_free {prog : Prog} {m m' : Mem} (h : SameShape m m') (rv : BitVec 64) (th : Thread) :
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

/-- One step of a running lane with oracle value `rv`, in memory of the extent of `M`. -/
def laneF (prog : Prog) (M : Mem) (rv : BitVec 64) (th : Thread) : Option (Thread × List LaneEvent) :=
  match th.running, siteAt prog th.dyn.label th.pc with
  | false, _ => none
  | true, some (.instr _ (.controlBarrier x m s)) =>
    some ({ th with pc := th.pc + 1, po := th.po + 1 }, [⟨.controlBarrier 0 x, m, s, false⟩])
  | true, some (.instr _ (.group ..)) => none
  | true, _ => match laneExec prog .free rv th M with
    | .ub _ => none
    | .ok (th', _, none) => some (th', [])
    | .ok (th', _, some (k, a)) => some ({ th' with po := th'.po + 1 }, [⟨k, a.scope, a.sem, a.isPriv⟩])

/-- `k` steps; step `j` has the oracle value `o j`. -/
def laneN (prog : Prog) (M : Mem) (o : Nat → BitVec 64) : Nat → Thread → Option (Thread × List LaneEvent)
  | 0, th => some (th, [])
  | k + 1, th => match laneN prog M o k th with
    | none => none
    | some (th', es) => match laneF prog M (o k) th' with
      | none => none
      | some (th'', es') => some (th'', es ++ es')

variable {prog : Prog} {M : Mem}

theorem laneN_congr {o o' : Nat → BitVec 64} : ∀ {k : Nat} {th : Thread}, (∀ j, j < k → o j = o' j) →
    laneN prog M o k th = laneN prog M o' k th
  | 0, _, _ => rfl
  | k + 1, th, h => by
    simp only [laneN, laneN_congr (k := k) fun j hj => h j (by omega), h k (by omega)]

theorem laneN_some_of_le {o : Nat → BitVec 64} {th : Thread} {k K : Nat} (hk : k ≤ K)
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

theorem laneF_running {rv : BitVec 64} {th : Thread} (h : (laneF prog M rv th).isSome) :
    th.running = true := by
  unfold laneF at h
  cases hr : th.running
  · rw [hr] at h; simp at h
  · rfl

/-- A lane that finishes after `K` steps is running before, and takes no other number of steps. -/
theorem laneN_final {o : Nat → BitVec 64} {th th' : Thread} {es : List LaneEvent} {k K : Nat}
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
  · have hx := laneExec_free (prog := prog) h.shape rv (s'.core.threads t)
    rw [hc] at hub ⊢
    unfold laneStep at hub ⊢
    rw [hm] at hub ⊢
    -- the lane is not at a subgroup instruction, where `laneExec` is undefined
    have key : ∀ {r}, laneExec prog .free rv (s'.core.threads t) s'.core.mem = .ok r →
        laneF prog M rv (s'.core.threads t) = match laneExec prog .free rv (s'.core.threads t) M with
          | .ub _ => none
          | .ok (th', _, none) => some (th', [])
          | .ok (th', _, some (k, a)) =>
            some ({ th' with po := th'.po + 1 }, [⟨k, a.scope, a.sem, a.isPriv⟩]) := by
      intro r hok
      unfold laneF
      rw [hr]
      split
      · contradiction
      · rename_i hsite; unfold laneExec at hok; rw [hsite] at hok; cases hok
      · rename_i hsite; exact absurd hsite (no_group hg)
      · rfl
    split at hub
    · cases hub
    · rename_i th mem hok
      rw [hok] at hx
      simp only
      cases hM : laneExec prog .free rv (s'.core.threads t) M with
      | ub r => rw [hM] at hx; cases hx
      | ok a =>
        obtain ⟨a1, a2, a3⟩ := a
        rw [hM] at hx
        obtain ⟨h1, h2, h3, -⟩ := hx
        simp only at h1 h2 h3
        subst h1 h2
        refine ⟨h3.trans h.shape, fun u => ?_⟩
        by_cases hu : u = t
        · subst hu
          exact .inr ⟨rv, by rw [key hok, hM]; simp [setLane, ofThread]⟩
        · exact .inl ⟨by simp [setLane, hu], rfl⟩
    · rename_i th mem kind acc hok
      rw [hok] at hx
      simp only
      cases hM : laneExec prog .free rv (s'.core.threads t) M with
      | ub r => rw [hM] at hx; cases hx
      | ok a =>
        obtain ⟨a1, a2, a3⟩ := a
        rw [hM] at hx
        obtain ⟨h1, h2, h3, -⟩ := hx
        simp only at h1 h2 h3
        subst h1 h2
        have hne := laneExec_kind hok _ rfl
        have hek : eraseKind kind = kind := by
          unfold eraseKind; split
          · exact absurd rfl (hne _ _)
          · rfl
        refine ⟨h3.trans h.shape, fun u => ?_⟩
        by_cases hu : u = t
        · subst hu
          exact .inr ⟨rv, by rw [key hok, hM]; simp [setLane, ofThread, erase, hek]⟩
        · have : ¬ env.tid t = env.tid u := fun he => hu (Fin.ext (tid_inj he).symm)
          exact .inl ⟨by simp [setLane, hu], by simp [ofThread, this]⟩
  · cases i <;> try cases hcls
    · exact absurd hsite (no_group hg)
    · rename_i x m sem
      rw [hc]
      refine ⟨h.shape, fun u => ?_⟩
      simp only [groupStep]
      generalize hact : s'.core.atSite (s'.core.threads t).dyn (s'.core.threads t).pc = act
      have hev := ofThread_barrier (env := env) act (fun u => (s'.core.threads u).po)
        (.controlBarrier s'.core.barriers x) m sem u
      by_cases ha : act u = true
      · refine .inr ⟨0, ?_⟩
        have ha' := ha
        rw [← hact] at ha'
        simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq] at ha'
        rw [hev, ite_eq_left ha, ite_eq_left ha]
        unfold laneF
        rw [ha'.1.1, ha'.1.2, ha'.2, hsite]
        rfl
      · exact .inl ⟨by rw [ite_eq_right ha], by rw [hev, ite_eq_right ha]⟩

/-- **A subgroup execution with free memory is a run of each lane.** -/
theorem free_lanes (hg : onlyBarriers prog = true) (hm : env.memMode = .free) {s s' : State n}
    {tr : List Emit} (h : Simt.Exec SSO env prog s tr s') (hM : SameShape s.core.mem M)
    (hub : s'.core.ub = none) : Lanes env prog M s tr s' := by
  induction h with
  | nil => exact ⟨hM, fun t => ⟨fun _ => 0, 0, rfl⟩⟩
  | snoc c _ hs ih => exact (ih (step_ub hs)).step hg hm hs hub

/-- **Lanes that finish without undefined behaviour on their own do so together.** If for every oracle each
lane finishes, no execution of the subgroup, under any policy, is undefined. -/
theorem free_safe (hg : onlyBarriers prog = true) (hm : env.memMode = .free) {s : State n}
    (hM : SameShape s.core.mem M) (hub : s.core.ub = none)
    (hK : ∀ t, ∃ K, ∀ o, ∃ r, laneN prog M o K (s.core.threads t) = some r ∧ r.1.running = false)
    (pol : SimtStepPolicy) : Safe pol env prog s := by
  refine safe_of_safe_sso (fun tr s' he => ?_) pol
  induction he with
  | nil => exact hub
  | @snoc tr ev s' s'' c hx hs ih =>
    have hl := free_lanes hg hm hx hM ih
    rcases sso_step hs with ⟨t, rv, rfl, hr, hc, -⟩ | ⟨t, b, i, -, hcls, hsite, hc, -⟩
    · obtain ⟨o, k, hk⟩ := hl.lane t
      obtain ⟨K, hK⟩ := hK t
      have hlt : k < K := by
        rcases laneN_final hK hk with h | h
        · exact h.1
        · rw [hr] at h; cases h.2
      -- run on with this step's oracle value
      let o' : Nat → BitVec 64 := fun j => if j = k then rv else o j
      obtain ⟨r, hr', -⟩ := hK o'
      have h1 := laneN_some_of_le (k := k + 1) hlt
        (show (laneN prog M o' K (s.core.threads t)).isSome by rw [hr']; rfl)
      rw [laneN, laneN_congr (o' := o) (fun j hj => by simp [o', Nat.ne_of_lt hj]), hk] at h1
      simp only [o', ite_true] at h1
      have hx' := laneExec_free (prog := prog) hl.shape rv (s'.core.threads t)
      rw [hc]
      unfold laneStep
      rw [hm]
      split
      · rename_i r' hu
        exfalso
        rw [hu] at hx'
        cases hM' : laneExec prog .free rv (s'.core.threads t) M with
        | ok a => rw [hM'] at hx'; cases hx'
        | ub r'' =>
          have hsite : ∃ b x m sem, siteAt prog (s'.core.threads t).dyn.label (s'.core.threads t).pc =
              some (.instr b (.controlBarrier x m sem)) := by
            unfold laneF at h1
            rw [hr] at h1
            split at h1
            · simp at h1
            · rename_i hF
              split at hF
              · cases hF
              · rename_i hx; exact ⟨_, _, _, _, hx⟩
              · cases hF
              · rw [hM'] at hF; cases hF
          obtain ⟨b, x, m, sem, hsite⟩ := hsite
          simp only [Simt.step] at hs
          have hcl : classAt prog (s'.core.threads t).dyn.label (s'.core.threads t).pc = .subgroup := by
            simp only [classAt, hsite, Instr.cls]
          simp [hcl, SimtStepPolicy.mode, Mode.laneOk] at hs
      · exact ih
      · exact ih
    · rw [hc]
      cases i <;> try cases hcls
      · exact absurd hsite (no_group hg)
      · exact ih

#leanspv_verify_axioms free_lanes
#leanspv_verify_axioms free_safe

end LeanSpv.Vulkan
