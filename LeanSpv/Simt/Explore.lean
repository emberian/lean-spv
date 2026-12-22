import LeanSpv.Simt.Hierarchy

/-!
# Exhaustive exploration in the kernel (`LeanSpv.Simt.Explore`)

The role TLC plays for the TLA+ model: enumerate every state a policy admits from a given start and
check a property of all of them. `explored_all` is the soundness theorem, so a claim about *all*
executions of a litmus test is a `decide` on `exploreAll`. Exploration is for `MemMode.sc`, where a
choice's oracle value is irrelevant (`step_sc`).
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

variable {n : Nat}

instance {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) funext_iff.symm

/-- Field by field, without the casts of a derived instance: lane functions that agree pointwise are
not definitionally equal, and a cast along their equality would block kernel evaluation. -/
instance : DecidableEq (State n) := fun s s' =>
  decidable_of_iff (s.core.threads = s'.core.threads ∧ s.core.mem = s'.core.mem ∧
      s.core.barriers = s'.core.barriers ∧ s.core.ub = s'.core.ub ∧ s.synced = s'.synced) <| by
    obtain ⟨⟨_, _, _, _⟩, _⟩ := s
    obtain ⟨⟨_, _, _, _⟩, _⟩ := s'
    simp [and_assoc]

/-! ## Enumerating choices -/

/-- All rearrangements of a list, by repeatedly choosing the head. -/
def perms {α : Type} [BEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | k + 1, l => l.flatMap fun a => (perms k (l.erase a)).map (a :: ·)

theorem mem_perms {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {k : Nat} {l' l : List α}, l'.Perm l → l.length ≤ k → l' ∈ perms k l
  | 0, l', l, h, hk => by
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simp [perms, h.eq_nil]
  | k + 1, l', [], h, _ => by simp [perms, h.eq_nil]
  | k + 1, [], b :: l, h, _ => by have := h.length_eq; simp at this
  | k + 1, a :: l', b :: l, h, hk => by
    have h' := List.cons_perm_iff_perm_erase.mp h
    simp only [perms, List.mem_flatMap, List.mem_map]
    refine ⟨a, h'.1, l', mem_perms h'.2 ?_, rfl⟩
    have := h'.2.length_eq
    have := h.length_eq
    simp at *
    omega

/-- One representative (oracle value `0`) of every choice that can be enabled. -/
def choices (pol : SimtStepPolicy) (prog : Prog) (s : State n) : List (Choice n) :=
  (List.finRange n).flatMap fun t =>
    let th := s.core.threads t
    if th.running then
      match pol.mode (classAt prog th.dyn.label th.pc) with
      | .independent => [.lane t 0]
      | .synchronous => [.lane t 0, .arrive t]
      | .collective =>
        .group t :: (perms n (lanes (s.core.atSite th.dyn th.pc))).map fun o =>
          .collective t (o.map fun u => (u, 0))
    else []

/-- The successor states of `s`. -/
def succStates (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) : List (State n) :=
  (choices pol prog s).filterMap fun c => (step pol env prog s c).map (·.1)

theorem loadCell_sc (rv : Oracle) (th : Thread) (mem : Mem) (p : Ptr) :
    loadCell .sc rv th mem p = loadCell .sc 0 th mem p := rfl

theorem loadAll_sc (rv : Oracle) (th : Thread) (mem : Mem) (p : Ptr) (acc : Access) :
    ∀ l : MemLayout, loadAll .sc rv th mem p acc l = loadAll .sc 0 th mem p acc l
  | [] => rfl
  | x :: xs => by
    simp only [loadAll, loadAll_sc rv th mem p acc xs]
    rfl

theorem laneExec_sc (prog : Prog) (rv : Oracle) (th : Thread) (mem : Mem) :
    laneExec prog .sc rv th mem = laneExec prog .sc 0 th mem := by
  unfold laneExec
  split
  · rfl
  · rename_i i _
    cases i
    case loadComposite | copyMemory => simp only [execInstr, loadAll_sc rv]
    all_goals rfl
  · rfl
  · rfl

theorem laneStep_sc {env : Env} (h : env.memMode = .sc) (prog : Prog) (t : Fin n) (rv : Oracle)
    (c : Core n) : laneStep env prog t rv c = laneStep env prog t 0 c := by
  unfold laneStep; rw [h, laneExec_sc]

theorem runLanes_sc {env : Env} (h : env.memMode = .sc) (prog : Prog) :
    ∀ (o : List (Fin n × Oracle)) (c : Core n),
      runLanes env prog o c = runLanes env prog ((o.map (·.1)).map fun u => (u, 0)) c
  | [], _ => rfl
  | (t, rv) :: o, c => by
    simp only [runLanes, List.map_cons, laneStep_sc h prog t rv, runLanes_sc h prog o]

/-- With sequentially consistent memory, `choices` misses no successor state. -/
theorem mem_succStates {pol : SimtStepPolicy} {env : Env} (hm : env.memMode = .sc) {prog : Prog}
    {s s' : State n} {ev : List Emit} {c : Choice n} (h : step pol env prog s c = some (s', ev)) :
    s' ∈ succStates pol env prog s := by
  have key : ∀ c', c' ∈ choices pol prog s → step pol env prog s c' = some (s', ev) →
      s' ∈ succStates pol env prog s := fun c' h1 h2 =>
    List.mem_filterMap.mpr ⟨c', h1, by simp [h2]⟩
  cases c with
  | lane t rv =>
    have h' : step pol env prog s (.lane t 0) = some (s', ev) := by
      simpa only [step, laneStep_sc hm prog t rv] using h
    refine key _ ?_ h'
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
      simp only [hen.1.2, ite_true]
      have h3 := hen.2
      split
      · simp
      · simp
      · rename_i hq; rw [hq] at h3; cases h3
    · cases h
  | arrive t =>
    refine key _ ?_ h
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
      simp [hen.1.1.1.2, hen.1.1.2]
    · cases h
  | collective t o =>
    have h' : step pol env prog s (.collective t ((o.map (·.1)).map fun u => (u, 0))) =
        some (s', ev) := by
      have e : ((o.map (·.1)).map fun u => ((u, 0) : Fin n × Oracle)).map (·.1) =
          o.map (·.1) := by simp
      simp only [step, e]
      rw [← runLanes_sc hm prog o]
      exact h
    refine key _ ?_ h'
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
      simp only [hen.1.1.1.1.2, ite_true, hen.1.1.2]
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨o.map (·.1), ?_, rfl⟩)
      refine mem_perms (isPermOf_iff.mp hen.2) ?_
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · cases h
  | group t =>
    refine key _ ?_ h
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      split at h
      · rename_i hsite
        split at h
        · rename_i hcls
          refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
          have hc : classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = .subgroup := by
            simp only [classAt, hsite, hcls]
          simp [hen.1.2, hc, SimtStepPolicy.mode]
        · cases h
      · cases h
    · cases h

/-- Explore from `s` (at most `fuel` expansions) and check `P` on every state found. `false` if the
exploration did not finish. -/
def exploreAll (pol : SimtStepPolicy) (env : Env) (prog : Prog) (fuel : Nat) (s : State n)
    (P : State n → Bool) : Bool :=
  let l := reachList (succStates pol env prog) (fun _ => true) fuel s
  closedFrom (succStates pol env prog) (fun _ => true) s l && l.all P

/-- A successful exploration covers every admitted execution. -/
theorem explored_all {pol : SimtStepPolicy} {env : Env} (hm : env.memMode = .sc) {prog : Prog}
    {fuel : Nat} {s : State n} {P : State n → Bool}
    (h : exploreAll pol env prog fuel s P = true) {tr : List Emit} {s' : State n}
    (he : Exec pol env prog s tr s') : P s' = true := by
  simp only [exploreAll, Bool.and_eq_true] at h
  have hp : PathIn (succStates pol env prog) (fun _ => true) s s' := by
    induction he with
    | nil => exact .refl rfl
    | snoc c _ hs ih => exact .tail ih (mem_succStates hm hs) rfl
  exact List.all_eq_true.mp h.2 _ ((mem_reachList_iff h.1).mpr hp)

/-! ## Running a given schedule -/

/-- Execute a list of choices. -/
def runChoices (pol : SimtStepPolicy) (env : Env) (prog : Prog) :
    List (Choice n) → State n → Option (State n × List Emit)
  | [], s => some (s, [])
  | c :: cs, s => match step pol env prog s c with
    | none => none
    | some (s', ev) => match runChoices pol env prog cs s' with
      | none => none
      | some (s'', ev') => some (s'', ev ++ ev')

theorem exec_of_runChoices {pol : SimtStepPolicy} {env : Env} {prog : Prog} :
    ∀ {cs : List (Choice n)} {s s' : State n} {tr : List Emit},
      runChoices pol env prog cs s = some (s', tr) → Exec pol env prog s tr s'
  | [], s, _, _, h => by cases h; exact .nil
  | c :: cs, s, s', tr, h => by
    simp only [runChoices] at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        cases h
        exact (Exec.one c h1).trans (exec_of_runChoices h2)

/-- Some schedule in `cs` reaches a state satisfying `P`. -/
theorem exec_of_schedule {pol : SimtStepPolicy} {env : Env} {prog : Prog} {s : State n}
    {P : State n → Bool} (cs : List (Choice n))
    (h : (match runChoices pol env prog cs s with | some r => P r.1 | none => false) = true) :
    ∃ tr s', Exec pol env prog s tr s' ∧ P s' = true := by
  split at h
  · rename_i r hr
    exact ⟨r.2, r.1, exec_of_runChoices hr, h⟩
  · cases h

#leanspv_verify_axioms mem_succStates
#leanspv_verify_axioms explored_all
#leanspv_verify_axioms exec_of_schedule

end LeanSpv.Simt
