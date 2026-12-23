import LeanSpv.Simt.Hierarchy

/-!
# A proof rule for kernels under `SSO` (`LeanSpv.Simt.Outline`)

Under `SSO` the lanes of a subgroup interleave freely between subgroup operations, so a kernel on 32
lanes has far too many executions to enumerate. `Outline` is the proof rule used instead. It gives,
for each lane `t`, the lane state `tr t k` after `k` of its own steps, independent of what other lanes
do in the meantime; the step numbers `colls` at which *all* lanes meet in a collective; and an
invariant relating shared memory to the vector of step counts. The obligations are local: one lane
step at a time (`lane`), one collective at a time (`group`), and, for each collective, that a lane
which has not arrived yet is visible as such to `Align` (`before`).

The conclusions are about every execution: no undefined behaviour and the stated final memory under
*any* policy (`Outline.safe`, `Outline.final`), and under `SSO` no deadlock (`Outline.progress`) and
no infinite execution (`Outline.terminates`).
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

variable {n : Nat}

/-- Attach the event count update of `laneStep`. -/
def bumpPo (th : Thread) (evs : List Proto) : Thread := { th with po := th.po + evs.length }

def bump (k : Fin n → Nat) (t : Fin n) : Fin n → Nat := fun u => if u = t then k t + 1 else k u

/-- No lane is past a collective that another lane has not executed. -/
def Together (colls : List Nat) (k : Fin n → Nat) : Prop :=
  ∀ c ∈ colls, ∀ t u, c < k t → c < k u

/-- A lane in state `th` keeps the collective at `(d, pc)` from firing. -/
def holdsUp (th : Thread) (d : Dyn) (pc : Nat) : Bool :=
  if th.dyn = d then th.pc != pc else th.mayReach d

theorem sum_lt {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) →
    (∃ a ∈ l, f a < g a) → (l.map f).sum < (l.map g).sum
  | [], _, h => by simp at h
  | a :: l, hle, h => by
    have h1 := hle a (by simp)
    have h2 : (l.map f).sum ≤ (l.map g).sum := by
      clear h
      induction l with
      | nil => simp
      | cons b l ih =>
        have := hle b (by simp)
        have := ih fun x hx => hle x (by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · simp [hx])
        simp only [List.map_cons, List.sum_cons]; omega
    simp only [List.map_cons, List.sum_cons]
    rcases h with ⟨x, hx, hlt⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := sum_lt (l := l) (fun x hx => hle x (by simp [hx])) ⟨x, hx, hlt⟩
      omega

structure Outline (env : Env) (prog : Prog) (s₀ : State n) where
  /-- Number of steps of each lane. -/
  len : Fin n → Nat
  /-- State of a lane after `k` steps. -/
  tr : Fin n → Nat → Thread
  /-- Step numbers of the collectives. -/
  colls : List Nat
  /-- Shared memory when lane `t` has made `k t` steps. -/
  MemInv : (Fin n → Nat) → Mem → Prop
  threads₀ : s₀.core.threads = fun t => tr t 0
  mem₀ : MemInv (fun _ => 0) s₀.core.mem
  ub₀ : s₀.core.ub = none
  running : ∀ t k, k ≤ len t → (tr t k).running = decide (k < len t)
  coll_lt : ∀ c ∈ colls, ∀ t, c < len t
  cls : ∀ t k, k < len t →
    (classAt prog (tr t k).dyn.label (tr t k).pc = .subgroup ↔ k ∈ colls)
  lane : ∀ (k : Fin n → Nat) (m : Mem) (t : Fin n) (rv : Oracle), (∀ u, k u ≤ len u) →
    Together colls k → MemInv k m → k t < len t → k t ∉ colls →
    ∃ th m' ev, laneExec prog env.memMode rv (tr t (k t)) m = .ok (th, m', ev) ∧
      bumpPo th ev = tr t (k t + 1) ∧ MemInv (bump k t) m'
  group : ∀ c ∈ colls, ∀ (t : Fin n) (b : Block Instr) (i : Instr),
    siteAt prog (tr t c).dyn.label (tr t c).pc = some (.instr b i) → ∀ core : Core n,
    core.threads = (fun u => tr u c) → core.ub = none →
    (groupStep env i (fun _ => true) core).1.threads = (fun u => tr u (c + 1)) ∧
    (groupStep env i (fun _ => true) core).1.ub = none ∧
    (groupStep env i (fun _ => true) core).1.mem = core.mem
  mem_group : ∀ c ∈ colls, ∀ m, MemInv (fun _ => c) m → MemInv (fun _ => c + 1) m
  same : ∀ c ∈ colls, ∀ t u, (tr t c).dyn = (tr u c).dyn ∧ (tr t c).pc = (tr u c).pc
  before : ∀ c ∈ colls, ∀ t u, ∀ j < c, holdsUp (tr u j) (tr t c).dyn (tr t c).pc = true

namespace Outline

variable {env : Env} {prog : Prog} {s₀ : State n} (o : Outline env prog s₀)

/-- The invariant: every lane is somewhere on its trace, and memory matches. -/
structure At (k : Fin n → Nat) (s : State n) : Prop where
  le : ∀ t, k t ≤ o.len t
  together : Together o.colls k
  threads : s.core.threads = fun t => o.tr t (k t)
  mem : o.MemInv k s.core.mem
  ub : s.core.ub = none

theorem at_start : o.At (fun _ => 0) s₀ :=
  ⟨fun _ => Nat.zero_le _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), o.threads₀, o.mem₀, o.ub₀⟩

variable {o}

theorem At.lane_step {k : Fin n → Nat} {s : State n} (h : o.At k s) {t : Fin n}
    (hlt : k t < o.len t) (hc : k t ∉ o.colls) (rv : Oracle) :
    o.At (bump k t) { s with core := (laneStep env prog t rv s.core).1 } := by
  obtain ⟨th, m', ev, hx, htr, hm⟩ :=
    o.lane k s.core.mem t rv h.le h.together h.mem hlt hc
  have ht : s.core.threads t = o.tr t (k t) := by rw [h.threads]
  have hthreads : setLane s.core.threads t (o.tr t (k t + 1)) = fun u => o.tr u (bump k t u) := by
    funext u
    by_cases hu : u = t
    · subst hu; simp [setLane, bump]
    · simp [setLane, bump, hu, h.threads]
  have hr : (laneStep env prog t rv s.core).1 =
      { s.core with threads := fun u => o.tr u (bump k t u), mem := m' } := by
    unfold laneStep
    rw [ht, hx]
    simp only [bumpPo] at htr
    simp only [htr, hthreads]
  rw [hr]
  refine ⟨fun u => ?_, fun c hcm a b hab => ?_, rfl, hm, h.ub⟩
  · by_cases hu : u = t
    · subst hu; simp only [bump, ite_true]; exact hlt
    · simpa [bump, hu] using h.le u
  · have hne : c ≠ k t := fun e => hc (e ▸ hcm)
    have ha : c < k a := by
      by_cases hu : a = t
      · subst hu; simp only [bump, ite_true] at hab; omega
      · simpa [bump, hu] using hab
    have hb := h.together c hcm a b ha
    by_cases hu : b = t
    · subst hu; simp only [bump, ite_true]; omega
    · simpa [bump, hu] using hb

/-- When a collective is enabled, all lanes are at it. -/
theorem At.all_at {k : Fin n → Nat} {s : State n} (h : o.At k s) {t : Fin n} (hc : k t ∈ o.colls)
    (ha : s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true) (u : Fin n) :
    k u = k t := by
  rcases Nat.lt_trichotomy (k u) (k t) with hu | hu | hu
  · exfalso
    simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const] at ha
    have h1 := ha u
    have h2 := o.before (k t) hc t u (k u) hu
    have h3 : (o.tr u (k u)).running = true := by
      rw [o.running u (k u) (h.le u)]
      exact decide_eq_true (Nat.lt_trans hu (o.coll_lt _ hc u))
    simp only [h.threads, h3, Bool.not_true, Bool.false_or] at h1
    unfold holdsUp at h2
    split at h2 <;> simp_all
  · exact hu
  · exact absurd (h.together (k t) hc u t hu) (Nat.lt_irrefl _)

theorem At.group_step {k : Fin n → Nat} {s : State n} (h : o.At k s) {t : Fin n} {b : Block Instr}
    {i : Instr} (hc : k t ∈ o.colls) (hall : ∀ u, k u = k t)
    (hs : siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = some (.instr b i)) :
    o.At (fun _ => k t + 1) { s with core := (groupStep env i
      (s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc) s.core).1 } := by
  have hth : s.core.threads = fun u => o.tr u (k t) := by
    rw [h.threads]; funext u; rw [hall u]
  have hact : s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc = fun _ => true := by
    funext u
    have hr : (o.tr u (k t)).running = true := by
      rw [o.running u (k t) (Nat.le_of_lt (o.coll_lt _ hc u))]
      exact decide_eq_true (o.coll_lt _ hc u)
    simp only [Core.atSite, hth, hr, (o.same _ hc u t).1, (o.same _ hc u t).2, beq_self_eq_true,
      Bool.and_self]
  rw [hact]
  rw [hth] at hs
  obtain ⟨h1, h2, h3⟩ := o.group (k t) hc t b i hs s.core hth h.ub
  have hm : o.MemInv (fun _ => k t) s.core.mem := by
    have : k = fun _ => k t := funext hall
    exact this ▸ h.mem
  refine ⟨fun u => o.coll_lt _ hc u, fun c _ _ _ h => h, h1, ?_, h2⟩
  show o.MemInv _ (groupStep env i (fun _ => true) s.core).1.mem
  rw [h3]
  exact o.mem_group _ hc _ hm

theorem At.running_iff {k : Fin n → Nat} {s : State n} (h : o.At k s) (t : Fin n) :
    (s.core.threads t).running = true ↔ k t < o.len t := by
  simp [h.threads, o.running t (k t) (h.le t)]

theorem At.cls_iff {k : Fin n → Nat} {s : State n} (h : o.At k s) {t : Fin n}
    (hlt : k t < o.len t) :
    classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = .subgroup ↔
      k t ∈ o.colls := by
  rw [h.threads]; exact o.cls t (k t) hlt

/-- Every `SSO` step moves the invariant forward: some lane advances, none goes back. -/
theorem At.step {k : Fin n → Nat} {s s' : State n} {ev : List Emit} {c : Choice n} (h : o.At k s)
    (hs : LeanSpv.Simt.step SSO env prog s c = some (s', ev)) :
    ∃ k', o.At k' s' ∧ (∀ t, k t ≤ k' t) ∧ ∃ t, k t < k' t := by
  have mode_ne : ∀ x, x ≠ .subgroup → SSO.mode x = .independent := by intro x; cases x <;> simp [SSO, SimtStepPolicy.mode]
  cases c with
  | lane t rv =>
    simp only [LeanSpv.Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      cases hs
      have hlt := (h.running_iff t).mp hen.1.2
      have hnc : k t ∉ o.colls := fun hc => by
        have := (h.cls_iff hlt).mpr hc
        rw [this] at hen
        exact absurd hen.2 (by simp [SimtStepPolicy.mode, Mode.laneOk])
      refine ⟨_, h.lane_step hlt hnc rv, fun u => ?_, t, by simp [bump]⟩
      by_cases hu : u = t
      · subst hu; simp [bump]
      · simp [bump, hu]
    · cases hs
  | arrive t =>
    simp only [LeanSpv.Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      have hm := hen.1.1.2
      cases hx : classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc <;>
        rw [hx] at hm <;> simp [SSO, SimtStepPolicy.mode] at hm
    · cases hs
  | collective t order =>
    simp only [LeanSpv.Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hen
      have hm := hen.1.1.2
      rw [mode_ne _ hen.1.1.1.2] at hm
      cases hm
    · cases hs
  | group t =>
    simp only [LeanSpv.Simt.step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      split at hs
      · rename_i b i hsite
        split at hs
        · rename_i hcls
          cases hs
          have hlt := (h.running_iff t).mp hen.1.2
          have hc : k t ∈ o.colls := (h.cls_iff hlt).mp (by simp only [classAt, hsite, hcls])
          have hall := h.all_at hc hen.2
          refine ⟨_, h.group_step hc hall hsite, fun u => ?_, t, by simp⟩
          rw [hall u]; exact Nat.le_succ _
        · cases hs
      · cases hs
    · cases hs

variable (o)
include o

theorem at_exec {tr : List Emit} {s : State n} (he : Exec SSO env prog s₀ tr s) :
    ∃ k, o.At k s := by
  induction he with
  | nil => exact ⟨_, o.at_start⟩
  | snoc c _ hs ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk', _⟩ := hk.step hs
    exact ⟨k', hk'⟩

/-- No execution under any policy has undefined behaviour. -/
theorem safe (p : SimtStepPolicy) : Safe p env prog s₀ :=
  safe_of_safe_sso (fun _ _ he => let ⟨_, h⟩ := o.at_exec he; h.ub) p

/-- Every completed execution under any policy ends with every lane at the end of its trace and with
the memory the invariant prescribes there. -/
theorem final {p : SimtStepPolicy} {tr : List Emit} {s : State n}
    (he : Exec p env prog s₀ tr s) (hd : s.core.done) :
    o.MemInv o.len s.core.mem ∧ s.core.threads = fun t => o.tr t (o.len t) := by
  obtain ⟨s', he', hc⟩ := exec_mono (weakensTo_sso p) he
  obtain ⟨k, hk⟩ := o.at_exec he'
  have hkl : k = o.len := by
    funext t
    have h1 := hk.le t
    have h2 : ¬ k t < o.len t := fun hlt => by
      have := (hk.running_iff t).mpr hlt
      rw [hc, hd t] at this
      cases this
    omega
  rw [← hc]
  exact ⟨hkl ▸ hk.mem, hkl ▸ hk.threads⟩

/-- No deadlock under `SSO`. -/
theorem progress {tr : List Emit} {s : State n} (he : Exec SSO env prog s₀ tr s) :
    s.core.done ∨ ∃ c s' ev, step SSO env prog s c = some (s', ev) := by
  obtain ⟨k, h⟩ := o.at_exec he
  have hub : s.core.ub.isNone = true := by simp [h.ub]
  by_cases hd : ∀ t, ¬ k t < o.len t
  · left; intro t
    have := mt (h.running_iff t).mp (hd t)
    simpa using this
  right
  obtain ⟨t, ht⟩ := Classical.not_forall.mp hd
  have ht := Classical.not_not.mp ht
  by_cases hex : ∃ u, k u < o.len u ∧ k u ∉ o.colls
  · obtain ⟨u, hu, hcu⟩ := hex
    have hm : SSO.mode (classAt prog (s.core.threads u).dyn.label (s.core.threads u).pc) =
        .independent := by
      have : classAt prog (s.core.threads u).dyn.label (s.core.threads u).pc ≠ .subgroup :=
        fun e => hcu ((h.cls_iff hu).mp e)
      revert this
      cases classAt prog (s.core.threads u).dyn.label (s.core.threads u).pc <;>
        simp [SSO, SimtStepPolicy.mode]
    suffices ∃ r, step SSO env prog s (.lane u 0) = some r from
      let ⟨r, hr⟩ := this; ⟨_, r.1, r.2, hr⟩
    simp only [step]
    rw [ite_eq_left (by simp only [hub, (h.running_iff u).mpr hu, hm, Mode.laneOk, Bool.and_self])]
    exact ⟨_, rfl⟩
  · -- every running lane is at a collective, and then all lanes are at the same one
    have hc : ∀ u, k u < o.len u → k u ∈ o.colls := fun u hu =>
      Classical.not_not.mp fun hn => hex ⟨u, hu, hn⟩
    have hall : ∀ u, k u = k t := by
      intro u
      rcases Nat.lt_trichotomy (k u) (k t) with hu | hu | hu
      · have hcu := hc u (Nat.lt_trans hu (Nat.lt_trans ht (Nat.lt_succ_self _)) |> fun _ =>
          Classical.byContradiction fun hn => by
            have h1 := h.le u
            have h2 := o.coll_lt _ (hc t ht) u
            omega)
        exact absurd (h.together _ hcu t u hu) (Nat.lt_irrefl _)
      · exact hu
      · exact absurd (h.together _ (hc t ht) u t hu) (Nat.lt_irrefl _)
    have hct := hc t ht
    have hcls := (h.cls_iff ht).mpr hct
    have ha : s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true := by
      simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const]
      intro u
      simp only [h.threads, hall u, (o.same _ hct u t).1, (o.same _ hct u t).2, ite_true,
        beq_self_eq_true, Bool.or_true]
    unfold classAt at hcls
    split at hcls
    · cases hcls
    · cases hcls
    · rename_i b i hsite
      suffices ∃ r, step SSO env prog s (.group t) = some r from
        let ⟨r, hr⟩ := this; ⟨_, r.1, r.2, hr⟩
      simp only [step]
      rw [ite_eq_left (by simp only [hub, (h.running_iff t).mpr ht, ha, Bool.and_self])]
      simp only [hsite]
      rw [ite_eq_left hcls]
      exact ⟨_, rfl⟩
    · cases hcls

/-- No infinite execution under `SSO`. -/
theorem terminates : Acc (fun s' s => ∃ c ev, step SSO env prog s c = some (s', ev)) s₀ := by
  suffices ∀ (m : Nat) (k : Fin n → Nat) (s : State n), o.At k s →
      ((List.finRange n).map fun t => o.len t - k t).sum ≤ m →
      Acc (fun s' s => ∃ c ev, step SSO env prog s c = some (s', ev)) s from
    this _ _ _ o.at_start (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro k s h hm
    refine ⟨_, fun s' ⟨c, ev, hs⟩ => ?_⟩
    obtain ⟨k', h', hle, t, ht⟩ := h.step hs
    have := sum_lt (l := List.finRange n) (f := fun t => o.len t - k' t)
      (g := fun t => o.len t - k t) (fun t _ => Nat.sub_le_sub_left (hle t) _)
      ⟨t, List.mem_finRange t, by have := h'.le t; omega⟩
    omega
  | succ m ih =>
    intro k s h hm
    refine ⟨_, fun s' ⟨c, ev, hs⟩ => ?_⟩
    obtain ⟨k', h', hle, t, ht⟩ := h.step hs
    have := sum_lt (l := List.finRange n) (f := fun t => o.len t - k' t)
      (g := fun t => o.len t - k t) (fun t _ => Nat.sub_le_sub_left (hle t) _)
      ⟨t, List.mem_finRange t, by have := h'.le t; omega⟩
    exact ih k' s' h' (by omega)

/-- Hence a completed `SSO` execution exists: the theorems about final states are not vacuous. -/
theorem exists_done : ∃ tr s, Exec SSO env prog s₀ tr s ∧ s.core.done := by
  suffices ∀ s, Acc (fun s' s => ∃ c ev, step SSO env prog s c = some (s', ev)) s →
      ∀ tr, Exec SSO env prog s₀ tr s → ∃ tr s, Exec SSO env prog s₀ tr s ∧ s.core.done from
    this s₀ o.terminates [] .nil
  intro s hacc
  induction hacc with
  | intro s _ ih =>
    intro tr he
    rcases o.progress he with hd | ⟨c, s', ev, hs⟩
    · exact ⟨tr, s, he, hd⟩
    · exact ih s' ⟨c, ev, hs⟩ _ (he.snoc c hs)

end Outline

/-! ## Building outlines -/

/-- The control part of a lane state. `regs` counts the registers defined so far. -/
structure Row where
  running : Bool := true
  dyn     : Dyn
  pc      : Nat := 0
  prev    : Id := 0
  stack   : List Frame := []
  regs    : Nat
  po      : Nat := 0
  deriving DecidableEq, Repr

/-- The lane state at a row, for a lane whose registers will in the end be `full` (newest first). -/
def Row.thread (r : Row) (full : List (Id × Value)) : Thread :=
  { running := r.running, dyn := r.dyn, pc := r.pc, prev := r.prev, stack := r.stack,
    regs := full.drop (full.length - r.regs), po := r.po }

/-- Number of registers the instruction defines, and of events it emits for shared-memory pointers. -/
def Instr.effect : Instr → Nat × Nat
  | .store .. | .controlBarrier .. | .memoryBarrier .. => (0, 1)
  | .load .. | .atomicRmw .. | .atomicCompareExchange .. => (1, 1)
  | .loadComposite _ _ l _ => (1, l.length)
  | .storeComposite _ _ l _ => (0, l.length)
  | .copyMemory _ _ l _ _ => (0, 2 * l.length)
  | _ => (1, 0)

/-- The rows of a lane that takes the branch `dec b` out of each conditional block `b`, for programs
without calls. -/
def walk (prog : Prog) (dec : Id → Bool) : Nat → Row → List Row
  | 0, _ => []
  | fuel + 1, r => r :: match siteAt prog r.dyn.label r.pc with
    | some (.label b) => walk prog dec fuel { r with pc := r.pc + 1, regs := r.regs + b.phis.length }
    | some (.instr _ i) => walk prog dec fuel
        { r with pc := r.pc + 1, regs := r.regs + i.effect.1, po := r.po + i.effect.2 }
    | some (.term b) =>
      let go l :=
        let t := branchTo r.dyn (caseTargets b.term) b.merge r.stack l
        walk prog dec fuel { r with dyn := t.1, stack := t.2, pc := 0, prev := b.label }
      match b.term with
      | .branch l => go l
      | .branchCond _ t f => go (if dec b.label then t else f)
      | .return_ => [{ r with running := false }]
      | _ => []
    | none => []

theorem laneExec_load {prog : Prog} {rv : Oracle} {th : Thread} {m : Mem} {b : Block Instr}
    {r p : Id} {acc : Access} {q : Ptr} {v : BitVec 64}
    (hs : siteAt prog th.dyn.label th.pc = some (.instr b (.load r p acc)))
    (hp : th.getS p = .ok (.ptr q)) (hq : q.isPrivate = false) (hr : m.read q = .ok v) :
    laneExec prog .sc rv th m = .ok (th.def_ r (.scalar (.ofCell q.ty v)), m,
      [(.read q.loc q.ty.bytes ⟨v⟩ acc.atomic, acc)]) := by
  unfold laneExec
  rw [hs]
  simp [execInstr, hp, Scalar.asPtr, loadCell, hq, hr, readEvent]

theorem laneExec_store {prog : Prog} {rv : Oracle} {th : Thread} {m m' : Mem} {b : Block Instr}
    {p v : Id} {acc : Access} {q : Ptr} {x : Scalar} {c : BitVec 64}
    (hs : siteAt prog th.dyn.label th.pc = some (.instr b (.store p v acc)))
    (hp : th.getS p = .ok (.ptr q)) (hq : q.isPrivate = false) (hv : th.getS v = .ok x)
    (hc : x.toCell q.ty = .ok c) (hw : m.write q c = .ok m') :
    laneExec prog .sc rv th m = .ok ({ th with pc := th.pc + 1 }, m',
      [(.write q.loc q.ty.bytes ⟨c⟩ acc.atomic, acc)]) := by
  unfold laneExec
  rw [hs]
  simp [execInstr, hp, Scalar.asPtr, storeCell, hq, hv, hc, hw, writeEvent]

theorem laneExec_bin {prog : Prog} {mode : MemMode} {rv : Oracle} {th : Thread} {m : Mem}
    {b : Block Instr} {r x y : Id} {op : BinOp} {vx vy v : Value}
    (hs : siteAt prog th.dyn.label th.pc = some (.instr b (.bin r op x y)))
    (hx : th.get x = .ok vx) (hy : th.get y = .ok vy) (hv : Value.bin op vx vy = .ok v) :
    laneExec prog mode rv th m = .ok (th.def_ r v, m, []) := by
  unfold laneExec
  rw [hs]
  simp [execInstr, hx, hy, hv]

theorem firstUb_ok {α : Type} {f : Fin n → Res α} {g : Fin n → α} {ls : List (Fin n)}
    (h : ∀ u, f u = .ok (g u)) : firstUb f ls = none := by
  simp [firstUb, h]

theorem groupStep_ok {env : Env} {r : Id} {op : GroupInstr} {args : List Id} {c : Core n}
    {vs : Fin n → List Value} {out : Fin n → Value}
    (hv : ∀ u, (c.threads u).getAll args = .ok (vs u))
    (ho : ∀ u, groupEval op (fun _ => true) vs u = .ok (out u)) :
    groupStep env (.group r op args) (fun _ => true) c =
      ({ c with threads := fun u => (c.threads u).def_ r (out u) }, []) := by
  have h1 : (fun u => ((c.threads u).getAll args).getD []) = vs := by
    funext u; rw [hv u]; rfl
  simp only [groupStep, firstUb_ok hv, h1, firstUb_ok ho, ite_true]
  congr 2
  funext u
  rw [ho u]; rfl

@[simp] theorem missing_all (c : Core n) : c.missing (fun _ => true) = false := by
  simp [Core.missing]

/-- A control barrier that every lane reaches. -/
theorem groupStep_barrier {env : Env} {exec scope : Scope} {sem : MemSemMask} (c : Core n) :
    (groupStep env (.controlBarrier exec scope sem) (fun _ => true) c).1 =
      { c with threads := fun u => { c.threads u with pc := (c.threads u).pc + 1, po := (c.threads u).po + 1 },
               barriers := c.barriers + 1 } := by
  simp [groupStep]

/-! ### Arrays indexed by lane -/

theorem read_ofFn {m : Mem} {p : Ptr} {sc : StorageClass} {bi : Nat}
    {f : Fin n → Option (BitVec 64)} {i : Fin n} {v : BitVec 64}
    (hf : m.at? p = some (.ofWords sc bi p.ty (List.ofFn f)))
    (ho : p.offset = p.ty.bytes * i.val) (hv : f i = some v) (ht : p.ty.trunc v = v) :
    m.read p = .ok v := by
  rw [Mem.read_ofWords (v := v) hf ho (by simp [hv]), ht]

theorem write_ofFn {m : Mem} {p : Ptr} {sc : StorageClass} {bi : Nat}
    {f : Fin n → Option (BitVec 64)} {i : Fin n} {v : BitVec 64}
    (hf : m.at? p = some (.ofWords sc bi p.ty (List.ofFn f)))
    (ho : p.offset = p.ty.bytes * i.val) : m.write p v = .ok (m.set p v) :=
  Mem.write_ofWords v hf ho (by simp)

theorem ofFn_set {α : Type} (f : Fin n → α) (i : Fin n) (v : α) :
    (List.ofFn f).set i.val v = List.ofFn fun j => if j = i then v else f j := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.length_ofFn] at h2
    by_cases h : i.val = k
    · subst h; simp
    · have : (⟨k, h2⟩ : Fin n) ≠ i := fun e => h (by rw [← e])
      simp [h, this]

theorem store_ofFn {sc : StorageClass} {bi off : Nat} {ty : ElemTy}
    {f : Fin n → Option (BitVec 64)} {i : Fin n} {v : BitVec 64} (ho : off = ty.bytes * i.val) :
    (Buffer.ofWords sc bi ty (List.ofFn f)).store off ty v =
      .ofWords sc bi ty (List.ofFn fun j => if j = i then some v else f j) := by
  subst ho
  rw [Buffer.store_ofWords (by simp), ofFn_set]

/-- Advancing lane `t` past step `k t` matters only to a threshold at `k t`. -/
theorem lt_bump {k : Fin n → Nat} {t : Fin n} {c : Nat} (h : k t ≠ c) (i : Fin n) :
    c < bump k t i ↔ c < k i := by
  by_cases hi : i = t
  · subst hi; simp only [bump, ite_true]; omega
  · simp [bump, hi]

#leanspv_verify_axioms Outline.safe
#leanspv_verify_axioms Outline.final
#leanspv_verify_axioms Outline.progress
#leanspv_verify_axioms Outline.terminates
#leanspv_verify_axioms Outline.exists_done

end LeanSpv.Simt
