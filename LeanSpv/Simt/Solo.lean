import LeanSpv.Simt.Hierarchy

/-!
# Lanes that keep to their own memory (`LeanSpv.Simt.Solo`)

If each lane, run on its own, terminates without undefined behaviour and touches only elements of the
storage buffer that no other lane touches, then every interleaving of the lanes is free of undefined
behaviour and ends with exactly the results of the solo runs.

`Runs q prog k th c th' c'` is a solo run of `k` steps in which the lane accesses only elements `i`
with `q i`; each step is required to behave the same on every buffer that agrees with `c` on those
elements, which is what lets the runs be interleaved. `Solo` is the invariant of the whole subgroup.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

abbrev Cells := List (Option (BitVec 64))

/-- Shared memory holding one storage buffer of 64-bit elements at binding 0. -/
def ssbo (c : Cells) : Mem := [⟨.storageBuffer, 0, .u64, c⟩]

/-- `d` has the size of `c` and the same owned elements. -/
structure Agree (q : Nat → Bool) (c d : Cells) : Prop where
  len : d.length = c.length
  own : ∀ i, q i = true → d[i]? = c[i]?

/-- `d'` has the size of `d` and the same elements that are not owned. -/
structure Keeps (q : Nat → Bool) (d d' : Cells) : Prop where
  len : d'.length = d.length
  other : ∀ i, q i = false → d'[i]? = d[i]?

theorem Agree.refl (q : Nat → Bool) (c : Cells) : Agree q c c := ⟨rfl, fun _ _ => rfl⟩
theorem Keeps.refl (q : Nat → Bool) (c : Cells) : Keeps q c c := ⟨rfl, fun _ _ => rfl⟩

/-- The event accesses one owned element of the storage buffer, or no memory. -/
def OwnEvent (q : Nat → Bool) : EventKind → Prop
  | .read l w _ _ | .write l w _ _ | .rmw l w _ _ =>
    ∃ i, q i = true ∧ l = ⟨.storageBuffer, 0, 8 * i⟩ ∧ w = 8
  | _ => True

/-- Count an emitted event, as `laneStep` does. -/
def Thread.bump (th : Thread) (ev : Option Proto) : Thread :=
  if ev.isSome then { th with po := th.po + 1 } else th

@[simp] theorem Thread.bump_none (th : Thread) : th.bump none = th := rfl
@[simp] theorem Thread.bump_some (th : Thread) (e : Proto) :
    th.bump (some e) = { th with po := th.po + 1 } := rfl

/-- One step of a lane from `th` to `th'`, on any buffer that agrees with `c` on the owned elements. -/
def LStep (q : Nat → Bool) (prog : Prog) (th : Thread) (c : Cells) (th' : Thread) (c' : Cells) :
    Prop :=
  ∀ d, Agree q c d → ∀ rv, ∃ t d' ev, laneExec prog .sc rv th (ssbo d) = .ok (t, ssbo d', ev) ∧
    t.bump ev = th' ∧ (∀ e, ev = some e → OwnEvent q e.1) ∧ Agree q c' d' ∧ Keeps q d d'

/-- A solo run of the given number of steps. -/
inductive Runs (q : Nat → Bool) (prog : Prog) :
    Nat → Thread → Cells → Thread → Cells → Prop where
  | refl (th : Thread) (c : Cells) : Runs q prog 0 th c th c
  | head {k : Nat} {th th₁ th₂ : Thread} {c c₁ c₂ : Cells} : th.running = true →
      LStep q prog th c th₁ c₁ → Runs q prog k th₁ c₁ th₂ c₂ → Runs q prog (k + 1) th c th₂ c₂

theorem Runs.trans {q : Nat → Bool} {prog : Prog} {k l : Nat} {a b d : Thread} {ca cb cd : Cells}
    (h : Runs q prog k a ca b cb) (h' : Runs q prog l b cb d cd) : Runs q prog (k + l) a ca d cd := by
  induction h with
  | refl => simpa using h'
  | @head k _ _ _ _ _ _ hr hs _ ih =>
    rw [Nat.add_right_comm]
    exact .head hr hs (ih h')

/-- Some solo run from here ends in a returned lane whose memory satisfies `P`. -/
def Finishes (q : Nat → Bool) (prog : Prog) (th : Thread) (c : Cells) (P : Cells → Prop) : Prop :=
  ∃ k th' c', Runs q prog k th c th' c' ∧ th'.running = false ∧ P c'

theorem Finishes.of_runs {q : Nat → Bool} {prog : Prog} {k : Nat} {a b : Thread} {ca cb : Cells}
    {P : Cells → Prop} (h : Runs q prog k a ca b cb) (h' : Finishes q prog b cb P) :
    Finishes q prog a ca P := by
  obtain ⟨l, th', c', hr, h1, h2⟩ := h'
  exact ⟨_, th', c', h.trans hr, h1, h2⟩

variable {n : Nat}

/-- Every lane is somewhere on its solo run, which ends in `F u` with memory `G u`. -/
structure Solo (prog : Prog) (q : Fin n → Nat → Bool) (c₀ : Cells) (F : Fin n → Thread)
    (G : Fin n → Cells) (k : Fin n → Nat) (s : State n) : Prop where
  ub : s.core.ub = none
  stopped : ∀ u, (F u).running = false
  mem : ∃ c, s.core.mem = ssbo c ∧ c.length = c₀.length ∧
    (∀ i, (∀ u, q u i = false) → c[i]? = c₀[i]?) ∧
    ∀ u, ∃ cu, Agree (q u) cu c ∧ Runs (q u) prog (k u) (s.core.threads u) cu (F u) (G u)

theorem laneStep_ok {env : Env} (hm : env.memMode = .sc) {prog : Prog} {t : Fin n} {rv : BitVec 64}
    {c : Core n} {th : Thread} {mem : Mem} {ev : Option Proto}
    (h : laneExec prog .sc rv (c.threads t) c.mem = .ok (th, mem, ev)) :
    (laneStep env prog t rv c).1 = { c with threads := setLane c.threads t (th.bump ev), mem } ∧
      ∀ e ∈ (laneStep env prog t rv c).2, e.thread = env.tid t ∧ ∃ a, ev = some (e.kind, a) := by
  unfold laneStep
  rw [hm, h]
  rcases ev with _ | ⟨kind, acc⟩
  · simp
  · simp

theorem Solo.lane {env : Env} (hm : env.memMode = .sc) {prog : Prog} {q : Fin n → Nat → Bool}
    (hq : ∀ u v i, u ≠ v → q u i = true → q v i = false)
    {c₀ : Cells} {F : Fin n → Thread} {G : Fin n → Cells} {k : Fin n → Nat} {s : State n}
    (h : Solo prog q c₀ F G k s) {t : Fin n} (ht : (s.core.threads t).running = true)
    (rv : BitVec 64) :
    ∃ m, k t = m + 1 ∧
      Solo prog q c₀ F G (fun u => if u = t then m else k u)
        { s with core := (laneStep env prog t rv s.core).1 } ∧
      ∀ e ∈ (laneStep env prog t rv s.core).2,
        ∃ u : Fin n, e.thread = env.tid u ∧ OwnEvent (q u) e.kind := by
  obtain ⟨hub, hstop, c, hc, hlen, hout, hrun⟩ := h
  obtain ⟨ct, hagr, hr⟩ := hrun t
  generalize hk : k t = kt at hr
  generalize hth : s.core.threads t = th at hr ht
  cases hr with
  | refl => rw [hstop t] at ht; cases ht
  | @head m _ th₁ _ _ c₁ _ _ hs hrest =>
    obtain ⟨t', d', ev, he, hb, hown, hagr', hkeep⟩ := hs c hagr rv
    obtain ⟨h1, h2⟩ := laneStep_ok (env := env) hm (t := t) (c := s.core) (rv := rv) (prog := prog)
      (th := t') (mem := ssbo d') (ev := ev) (by rw [hth, hc]; exact he)
    refine ⟨m, rfl, ?_, ?_⟩
    · rw [h1]
      refine ⟨hub, hstop, d', rfl, hkeep.len.trans hlen, fun i hi => ?_, fun u => ?_⟩
      · rw [hkeep.other i (hi t), hout i hi]
      · by_cases hu : u = t
        · subst hu
          exact ⟨c₁, hagr', by simpa [setLane, hb] using hrest⟩
        · obtain ⟨cu, ha, hru⟩ := hrun u
          refine ⟨cu, ⟨hkeep.len.trans ha.len, fun i hi => ?_⟩, by simpa [setLane, hu] using hru⟩
          rw [hkeep.other i (hq u t i hu hi), ha.own i hi]
    · intro e he'
      obtain ⟨h3, a, h4⟩ := h2 e he'
      exact ⟨t, h3, hown _ h4⟩

/-- A lane about to execute a subgroup instruction cannot be on a solo run. -/
theorem not_subgroup_of_laneExec {prog : Prog} {rv : BitVec 64} {th : Thread} {mem : Mem}
    {r : Thread × Mem × Option Proto} (h : laneExec prog .sc rv th mem = .ok r) :
    classAt prog th.dyn.label th.pc ≠ .subgroup := by
  unfold laneExec at h
  unfold classAt
  split at h
  · rename_i hs; simp [hs]
  · rename_i b i hs
    simp only [hs]
    cases i <;> simp [Instr.cls] <;> cases h
  · rename_i hs; simp [hs]
  · cases h

theorem Solo.not_subgroup {prog : Prog} {q : Fin n → Nat → Bool} {c₀ : Cells} {F : Fin n → Thread}
    {G : Fin n → Cells} {k : Fin n → Nat} {s : State n} (h : Solo prog q c₀ F G k s) {t : Fin n}
    (ht : (s.core.threads t).running = true) :
    classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc ≠ .subgroup := by
  obtain ⟨-, hstop, c, -, -, -, hrun⟩ := h
  obtain ⟨ct, hagr, hr⟩ := hrun t
  generalize k t = kt at hr
  generalize s.core.threads t = th at hr ht
  cases hr with
  | refl => rw [hstop t] at ht; cases ht
  | head _ hs _ =>
    obtain ⟨_, _, _, he, _⟩ := hs c hagr 0
    exact not_subgroup_of_laneExec he

/-- The invariant survives every step `SSO` allows. -/
theorem Solo.step {env : Env} (hm : env.memMode = .sc) {prog : Prog} {q : Fin n → Nat → Bool}
    (hq : ∀ u v i, u ≠ v → q u i = true → q v i = false)
    {c₀ : Cells} {F : Fin n → Thread} {G : Fin n → Cells} {k : Fin n → Nat} {s s' : State n}
    {ev : List Emit} {c : Choice n} (h : Solo prog q c₀ F G k s)
    (hs : step SSO env prog s c = some (s', ev)) :
    (∃ k', Solo prog q c₀ F G k' s') ∧
      ∀ e ∈ ev, ∃ u : Fin n, e.thread = env.tid u ∧ OwnEvent (q u) e.kind := by
  have mode : ∀ t : Fin n, (s.core.threads t).running = true →
      SSO.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) = .independent := by
    intro t ht
    have := h.not_subgroup ht
    revert this
    cases classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc <;> simp [SSO, SimtStepPolicy.mode]
  cases c with
  | lane t rv =>
    simp only [Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      cases hs
      obtain ⟨m, -, h1, h2⟩ := h.lane (env := env) hm hq hen.1.2 rv
      exact ⟨⟨_, h1⟩, h2⟩
    · cases hs
  | arrive t =>
    simp only [Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      rw [mode t hen.1.1.1.2] at hen
      cases hen.1.1.2
    · cases hs
  | collective t o =>
    simp only [Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      rw [mode t hen.1.1.1.1.2] at hen
      cases hen.1.1.2
    · cases hs
  | group t =>
    simp only [Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      split at hs
      · rename_i hsite
        split at hs
        · rename_i hcls
          have := h.not_subgroup hen.1.2
          simp [classAt, hsite, hcls] at this
        · cases hs
      · cases hs
    · cases hs

theorem Solo.exec {env : Env} (hm : env.memMode = .sc) {prog : Prog} {q : Fin n → Nat → Bool}
    (hq : ∀ u v i, u ≠ v → q u i = true → q v i = false)
    {c₀ : Cells} {F : Fin n → Thread} {G : Fin n → Cells} {k : Fin n → Nat} {s s' : State n}
    {tr : List Emit} (h : Solo prog q c₀ F G k s) (he : Exec SSO env prog s tr s') :
    (∃ k', Solo prog q c₀ F G k' s') ∧
      ∀ e ∈ tr, ∃ u : Fin n, e.thread = env.tid u ∧ OwnEvent (q u) e.kind := by
  induction he with
  | nil => exact ⟨⟨k, h⟩, by simp⟩
  | snoc c _ hs ih =>
    obtain ⟨⟨k', h'⟩, htr⟩ := ih
    obtain ⟨h1, h2⟩ := h'.step hm hq hs
    refine ⟨h1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact htr e he
    · exact h2 e he

/-- When all lanes have returned, each owned element holds what the owner's solo run left there and
every other element is untouched. -/
theorem Solo.final {prog : Prog} {q : Fin n → Nat → Bool} {c₀ : Cells} {F : Fin n → Thread}
    {G : Fin n → Cells} {k : Fin n → Nat} {s : State n} (h : Solo prog q c₀ F G k s)
    (hd : s.core.done) :
    ∃ c, s.core.mem = ssbo c ∧ c.length = c₀.length ∧
      (∀ i, (∀ u, q u i = false) → c[i]? = c₀[i]?) ∧
      ∀ u i, q u i = true → c[i]? = (G u)[i]? := by
  obtain ⟨-, -, c, hc, hlen, hout, hrun⟩ := h
  refine ⟨c, hc, hlen, hout, fun u i hi => ?_⟩
  obtain ⟨cu, ha, hr⟩ := hrun u
  have hu := hd u
  generalize k u = ku at hr
  generalize s.core.threads u = th at hr hu
  generalize F u = fu at hr
  generalize G u = gu at hr ⊢
  cases hr with
  | refl => exact ha.own i hi
  | head hrun _ _ => rw [hu] at hrun; cases hrun

theorem sum_update_lt {k : Fin n → Nat} {t : Fin n} {m : Nat} (h : k t = m + 1) :
    ((List.finRange n).map fun u => if u = t then m else k u).sum < ((List.finRange n).map k).sum := by
  have key : ∀ l : List (Fin n),
      (l.map fun u => if u = t then m else k u).sum ≤ (l.map k).sum ∧
        (t ∈ l → (l.map fun u => if u = t then m else k u).sum < (l.map k).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases ha : a = t
      · subst ha; simp only [ite_true, h]; exact ⟨by omega, fun _ => by omega⟩
      · simp only [ha, ite_false]
        refine ⟨by omega, ?_⟩
        rintro (rfl | hl)
        · exact absurd rfl ha
        · have := ih.2 hl; omega
  exact (key _).2 (List.mem_finRange t)

/-- Execution can always be continued until all lanes have returned. -/
theorem Solo.completes {env : Env} (hm : env.memMode = .sc) {prog : Prog} {q : Fin n → Nat → Bool}
    (hq : ∀ u v i, u ≠ v → q u i = true → q v i = false)
    {c₀ : Cells} {F : Fin n → Thread} {G : Fin n → Cells} {k : Fin n → Nat} {s : State n}
    (h : Solo prog q c₀ F G k s) : ∃ tr s', Exec SSO env prog s tr s' ∧ s'.core.done := by
  generalize hN : ((List.finRange n).map k).sum = N
  induction N using Nat.strongRecOn generalizing k s with
  | _ N ih =>
    by_cases hd : s.core.done
    · exact ⟨[], s, .nil, hd⟩
    · obtain ⟨t, ht⟩ := Classical.not_forall.mp hd
      have ht : (s.core.threads t).running = true := by simpa using ht
      obtain ⟨m, hk, h1, -⟩ := h.lane (env := env) hm hq ht 0
      obtain ⟨tr, s', he, hd'⟩ := ih _ (hN ▸ sum_update_lt hk) h1 rfl
      have hs : Simt.step SSO env prog s (.lane t 0) =
          some ({ s with core := (laneStep env prog t 0 s.core).1 }, (laneStep env prog t 0 s.core).2) := by
        have hc := h.not_subgroup ht
        have : (SSO.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc)).laneOk
            (s.synced.contains ((s.core.threads t).dyn, (s.core.threads t).pc)) = true := by
          revert hc
          cases classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc <;>
            simp [SSO, SimtStepPolicy.mode, Mode.laneOk]
        simp only [Simt.step, h.ub, ht, this, Option.isNone_none, Bool.and_self, ite_true]
      exact ⟨_, s', (Exec.one _ hs).trans he, hd'⟩

#leanspv_verify_axioms Solo.exec
#leanspv_verify_axioms Solo.final
#leanspv_verify_axioms Solo.completes

end LeanSpv.Simt
