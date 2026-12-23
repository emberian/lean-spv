import LeanSpv.Simt.SimtStep

/-!
# The model hierarchy and stability of participant sets (`LeanSpv.Simt.Hierarchy`)

`exec_mono`: weakening the mode of any instruction class only adds executions. The simulation keeps
the lanes, the memory, the emitted events *and their order*: a collective step is replayed as one
step per lane in its serialization order. `cm_sub_sm`, `sm_sub_scf`, `scf_sub_sso` are instances, and
`safe_of_safe_sso` is the consequence used for kernels: verify under `SSO`, and every direct model is
covered.

`participants_stable`: when a group step fires on a dynamic block, the set of lanes in that block is
final. This is what justifies computing the unknown set from lane states.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

variable {n : Nat}

/-! ## Inclusion -/

/-- `a.weakensTo b`: a class in mode `a` may be given mode `b`. -/
def Mode.weakensTo : Mode → Mode → Bool
  | .collective, _ => true
  | .synchronous, .collective => false
  | .synchronous, _ => true
  | .independent, .independent => true
  | .independent, _ => false

/-- `q` is pointwise at most as synchronizing as `p`. -/
def SimtStepPolicy.weakensTo (p q : SimtStepPolicy) : Bool :=
  p.control.weakensTo q.control && p.memory.weakensTo q.memory && p.local_.weakensTo q.local_

theorem mode_weakens {p q : SimtStepPolicy} (h : p.weakensTo q = true) (k : Class) :
    (p.mode k).weakensTo (q.mode k) = true := by
  simp only [SimtStepPolicy.weakensTo, Bool.and_eq_true] at h
  cases k
  · exact h.1.1
  · exact h.1.2
  · rfl
  · exact h.2

theorem Exec.trans {pol : SimtStepPolicy} {env : Env} {prog : Prog} {s s' s'' : State n}
    {tr tr' : List Emit} (h : Exec pol env prog s tr s') (h' : Exec pol env prog s' tr' s'') :
    Exec pol env prog s (tr ++ tr') s'' := by
  induction h' with
  | nil => simpa using h
  | snoc c _ hs ih => rw [← List.append_assoc]; exact .snoc c ih hs

theorem Exec.one {pol : SimtStepPolicy} {env : Env} {prog : Prog} {s s' : State n}
    {ev : List Emit} (c : Choice n) (h : step pol env prog s c = some (s', ev)) :
    Exec pol env prog s ev s' := by simpa using Exec.snoc c .nil h

/-- A lane step leaves every other lane alone. -/
theorem laneStep_other (env : Env) (prog : Prog) {t u : Fin n} (rv : Oracle) (c : Core n)
    (h : u ≠ t) : ((laneStep env prog t rv c).1).threads u = c.threads u := by
  unfold laneStep
  split <;> simp [setLane, h]

/-- The mode under `q` of the instruction at a program point. -/
def modeAt (q : SimtStepPolicy) (prog : Prog) (x : Dyn × Nat) : Mode :=
  q.mode (classAt prog x.1.label x.2)

/-- Replay of a serialized group: each lane is still at its instruction when its turn comes. -/
theorem replay_lanes {q : SimtStepPolicy} {env : Env} {prog : Prog} {x : Dyn × Nat}
    {synced : List (Dyn × Nat)}
    (hm : modeAt q prog x = .independent ∨ (modeAt q prog x = .synchronous ∧ x ∈ synced)) :
    ∀ (order : List (Fin n × Oracle)) (c : Core n), (order.map (·.1)).Nodup →
      (∀ u ∈ order.map (·.1), c.atSite x.1 x.2 u = true) →
      Exec q env prog ⟨c, synced⟩ (runLanes env prog order c).2 ⟨(runLanes env prog order c).1, synced⟩
  | [], c, _, _ => .nil
  | (t, rv) :: o, c, hn, hs => by
    unfold runLanes
    split
    · exact .nil
    · rename_i hub
      have ht := hs t (by simp)
      simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨⟨h1, h2⟩, h3⟩ := ht
      simp only [List.map_cons, List.nodup_cons] at hn
      refine Exec.trans (Exec.one (.lane t rv) ?_)
        (replay_lanes hm o (laneStep env prog t rv c).1 hn.2 fun u hu => ?_)
      · have hub' : c.ub.isNone = true := by cases hc : c.ub <;> simp_all
        have hok : (q.mode (classAt prog (c.threads t).dyn.label (c.threads t).pc)).laneOk
            (synced.contains ((c.threads t).dyn, (c.threads t).pc)) = true := by
          rw [h2, h3]
          simp only [modeAt] at hm
          rcases hm with hm | ⟨hm, hx⟩
          · rw [hm]; rfl
          · rw [hm]; simpa [Mode.laneOk] using hx
        simp only [step]
        rw [ite_eq_left (by simp only [hub', h1, hok, Bool.and_self])]
      · have hne : u ≠ t := fun e => hn.1 (e ▸ hu)
        have := hs u (by simp only [List.map_cons, List.mem_cons]; exact .inr hu)
        simpa only [Core.atSite, laneStep_other env prog rv c hne] using this

/-- The simulation relation: equal cores, and every alignment `q` cares about is recorded. -/
structure Sim (q : SimtStepPolicy) (prog : Prog) (s s' : State n) : Prop where
  core : s'.core = s.core
  synced : ∀ x ∈ s.synced, modeAt q prog x = .synchronous → x ∈ s'.synced

theorem step_sim {p q : SimtStepPolicy} (h : p.weakensTo q = true) {env : Env} {prog : Prog}
    {s s' s₂ : State n} {ev : List Emit} {c : Choice n} (hs : step p env prog s c = some (s₂, ev))
    (hsim : Sim q prog s s') : ∃ s₂', Exec q env prog s' ev s₂' ∧ Sim q prog s₂ s₂' := by
  obtain ⟨core', synced'⟩ := s'
  obtain ⟨rfl, hsy⟩ := hsim
  cases c with
  | lane t rv =>
    have hw := mode_weakens h (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc)
    simp only [step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      obtain ⟨⟨h1, h2⟩, h3⟩ := hen
      cases hs
      refine ⟨⟨(laneStep env prog t rv s.core).1, synced'⟩, Exec.one (.lane t rv) ?_, rfl, hsy⟩
      have hok : (q.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc)).laneOk
          (synced'.contains ((s.core.threads t).dyn, (s.core.threads t).pc)) = true := by
        revert hw h3
        cases hp : p.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) <;>
          cases hq : q.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) <;>
          simp [Mode.weakensTo, Mode.laneOk]
        exact fun hx => hsy _ hx hq
      simp only [step]
      rw [ite_eq_left (by simp only [h1, h2, hok, Bool.and_self])]
    · cases hs
  | arrive t =>
    have hw := mode_weakens h (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc)
    simp only [step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hen
      cases hs
      rw [h3] at hw
      by_cases hq : modeAt q prog ((s.core.threads t).dyn, (s.core.threads t).pc) = .synchronous
      · by_cases hx : ((s.core.threads t).dyn, (s.core.threads t).pc) ∈ synced'
        · refine ⟨⟨s.core, synced'⟩, .nil, rfl, fun x hx' hm => ?_⟩
          rcases List.mem_cons.mp hx' with rfl | hx'
          · exact hx
          · exact hsy x hx' hm
        · refine ⟨⟨s.core, ((s.core.threads t).dyn, (s.core.threads t).pc) :: synced'⟩,
            Exec.one (.arrive t) ?_, rfl, fun x hx' hm => ?_⟩
          · simp only [step]
            rw [ite_eq_left]
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨⟨⟨⟨h1, h2⟩, hq⟩, h4⟩, by simpa using hx⟩
          · rcases List.mem_cons.mp hx' with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsy x hx' hm)
      · refine ⟨⟨s.core, synced'⟩, .nil, rfl, fun x hx' hm => ?_⟩
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact absurd hm hq
        · exact hsy x hx' hm
    · cases hs
  | collective t order =>
    have hw := mode_weakens h (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc)
    simp only [step] at hs
    split at hs
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hen
      cases hs
      have hperm := isPermOf_iff.mp h6
      have hnd : (order.map (·.1)).Nodup := hperm.symm.nodup (lanes_nodup _)
      have hat : ∀ u ∈ order.map (·.1),
          s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc u = true :=
        fun u hu => mem_lanes.mp (hperm.mem_iff.mp hu)
      cases hq : q.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) with
      | collective =>
        refine ⟨⟨_, synced'⟩, Exec.one (.collective t order) ?_, rfl, hsy⟩
        simp only [step]
        rw [ite_eq_left]
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hq⟩, h5⟩, h6⟩
      | independent =>
        exact ⟨⟨_, synced'⟩,
          replay_lanes (x := ((s.core.threads t).dyn, (s.core.threads t).pc)) (.inl hq) order _ hnd hat,
          rfl, hsy⟩
      | synchronous =>
        have hq' : modeAt q prog ((s.core.threads t).dyn, (s.core.threads t).pc) = .synchronous := hq
        by_cases hx : ((s.core.threads t).dyn, (s.core.threads t).pc) ∈ synced'
        · exact ⟨⟨_, synced'⟩, replay_lanes (.inr ⟨hq', hx⟩) order _ hnd hat, rfl, hsy⟩
        · refine ⟨⟨_, ((s.core.threads t).dyn, (s.core.threads t).pc) :: synced'⟩, ?_, rfl,
            fun x hx' hm => List.mem_cons_of_mem _ (hsy x hx' hm)⟩
          refine Exec.trans (tr := []) (Exec.one (.arrive t) ?_)
            (replay_lanes (.inr ⟨hq', List.mem_cons_self⟩) order _ hnd hat)
          simp only [step]
          rw [ite_eq_left]
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨⟨⟨h1, h2⟩, hq⟩, h5⟩, by simpa using hx⟩
    · cases hs
  | group t =>
    simp only [step] at hs
    split at hs
    · rename_i hen
      split at hs
      · rename_i b i hsite
        split at hs
        · rename_i hcls
          cases hs
          refine ⟨⟨_, synced'⟩, Exec.one (.group t) ?_, rfl, hsy⟩
          simp only [step]
          rw [ite_eq_left hen]
          simp only [hsite]
          rw [ite_eq_left hcls]
        · cases hs
      · cases hs
    · cases hs

/-- Weakening a policy only adds executions: same lanes, same memory, same events in the same order. -/
theorem exec_mono {p q : SimtStepPolicy} (h : p.weakensTo q = true) {env : Env} {prog : Prog}
    {s s' : State n} {tr : List Emit} (he : Exec p env prog s tr s') :
    ∃ s'', Exec q env prog s tr s'' ∧ s''.core = s'.core := by
  suffices ∃ s'', Exec q env prog s tr s'' ∧ Sim q prog s' s'' from
    let ⟨s'', h1, h2⟩ := this; ⟨s'', h1, h2.core⟩
  induction he with
  | nil => exact ⟨s, .nil, rfl, fun _ hx _ => hx⟩
  | snoc c _ hs ih =>
    obtain ⟨s₁, he₁, hsim⟩ := ih
    obtain ⟨s₂, he₂, hsim₂⟩ := step_sim h hs hsim
    exact ⟨s₂, he₁.trans he₂, hsim₂⟩

/-- `Admits pol env prog s tr c`: some execution of the model emits `tr` and ends in `c`. -/
def Admits (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) (tr : List Emit)
    (c : Core n) : Prop := ∃ s', Exec pol env prog s tr s' ∧ s'.core = c

theorem admits_mono {p q : SimtStepPolicy} (h : p.weakensTo q = true) {env : Env} {prog : Prog}
    {s : State n} {tr : List Emit} {c : Core n} :
    Admits p env prog s tr c → Admits q env prog s tr c := by
  rintro ⟨s', he, rfl⟩
  exact exec_mono h he

theorem cm_sub_sm {env : Env} {prog : Prog} {s : State n} {tr : List Emit} {c : Core n} :
    Admits CM env prog s tr c → Admits SM env prog s tr c := admits_mono rfl

theorem sm_sub_scf {env : Env} {prog : Prog} {s : State n} {tr : List Emit} {c : Core n} :
    Admits SM env prog s tr c → Admits SCF env prog s tr c := admits_mono rfl

theorem scf_sub_sso {env : Env} {prog : Prog} {s : State n} {tr : List Emit} {c : Core n} :
    Admits SCF env prog s tr c → Admits SSO env prog s tr c := admits_mono rfl

/-- Safety is inherited by stronger policies. -/
theorem safe_mono {p q : SimtStepPolicy} (h : p.weakensTo q = true) {env : Env} {prog : Prog}
    {s : State n} (hq : Safe q env prog s) : Safe p env prog s := fun tr s' he => by
  obtain ⟨s'', he', hc⟩ := exec_mono h he
  rw [← hc]; exact hq tr s'' he'

/-- `SSO` is below every policy whose local instructions are not synchronized. -/
theorem weakensTo_sso (p : SimtStepPolicy) : p.weakensTo SSO = true := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- `Lockstep` is above every policy. -/
theorem lockstep_weakensTo (p : SimtStepPolicy) : Lockstep.weakensTo p = true := rfl

theorem safe_of_safe_sso {env : Env} {prog : Prog} {s : State n} (h : Safe SSO env prog s)
    (p : SimtStepPolicy) : Safe p env prog s := safe_mono (weakensTo_sso p) h

/-! ## Stability of participant sets -/

theorem mayReach_header {d : Dyn} {pc : Nat} {cs : List Id} {m : MergeAnn} {fs : List Frame} {f : Frame}
    (hf : f ∈ openFrame d cs m fs) :
    (∀ l, f.mergeLabel = l → mayReach d pc fs (.merge f.header l) = true) ∧
    (∀ l it, f.cont = some (l, it) → mayReach d pc fs (.cont it l) = true) ∧
    (∀ l ∈ f.cases, mayReach d pc fs (.step f.header l) = true) := by
  have old : ∀ g ∈ fs, (∀ l, g.mergeLabel = l → mayReach d pc fs (.merge g.header l) = true) ∧
      (∀ l it, g.cont = some (l, it) → mayReach d pc fs (.cont it l) = true) ∧
      (∀ l ∈ g.cases, mayReach d pc fs (.step g.header l) = true) := by
    intro g hg
    refine ⟨?_, ?_, fun l hl => ?_⟩
    rotate_left 2
    · simp only [mayReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
      exact .inr ⟨g, hg, rfl, hl⟩
    · intro l hl
      simp only [mayReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact .inr ⟨g, hg, rfl, hl⟩
    · intro l it hc
      simp only [mayReach, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact .inr ⟨g, hg, hc⟩
  have new : ∀ l, mayReach d pc fs (.merge d l) = true ∧ mayReach d pc fs (.cont d l) = true ∧
      mayReach d pc fs (.step d l) = true := by
    intro l; simp [mayReach]
  cases m with
  | none => exact old f hf
  | selectionMerge m =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨fun l _ => (new l).1, fun l it hc => (by cases hc), fun l _ => (new l).2.2⟩
    · exact old f hf
  | loopMerge m c =>
    cases fs with
    | nil =>
      simp only [openFrame, List.mem_singleton] at hf
      subst hf
      exact ⟨fun l _ => (new l).1, fun l it hc => by cases hc; exact (new _).2.1, fun l h => by cases h⟩
    | cons g gs =>
      simp only [openFrame] at hf
      split at hf
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨fun l hl => (old g (by simp)).1 l hl, fun l it hc => by cases hc; exact (new _).2.1,
            fun l hl => (old g (by simp)).2.2 l hl⟩
        · exact old f (by simp [hf])
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨fun l _ => (new l).1, fun l it hc => by cases hc; exact (new _).2.1, fun l h => by cases h⟩
        · exact old f hf

/-- What a reconvergence returns, in terms of the frames it searched. -/
theorem reconverge_spec {l : Id} : ∀ {fs : List Frame} {d' : Dyn} {fs' : List Frame},
    reconverge l fs = some (d', fs') →
    ((∃ f ∈ fs, f.mergeLabel = l ∧ d' = .merge f.header l) ∨
      (∃ f ∈ fs, ∃ it, f.cont = some (l, it) ∧ d' = .cont it l)) ∧
    ∀ g ∈ fs', ∃ f ∈ fs, g.header = f.header ∧ g.mergeLabel = f.mergeLabel ∧
      (∀ x, g.cont = some x → f.cont = some x) ∧ ∀ l ∈ g.cases, l ∈ f.cases
  | [], _, _, h => by simp [reconverge] at h
  | f :: fs, d', fs', h => by
    have rest : reconverge l fs = some (d', fs') → _ := fun h => reconverge_spec h
    have lift : reconverge l fs = some (d', fs') →
        ((∃ f' ∈ f :: fs, f'.mergeLabel = l ∧ d' = .merge f'.header l) ∨
          (∃ f' ∈ f :: fs, ∃ it, f'.cont = some (l, it) ∧ d' = .cont it l)) ∧
        ∀ g ∈ fs', ∃ f' ∈ f :: fs, g.header = f'.header ∧ g.mergeLabel = f'.mergeLabel ∧
          (∀ x, g.cont = some x → f'.cont = some x) ∧ ∀ l ∈ g.cases, l ∈ f'.cases := by
      intro h
      obtain ⟨h1, h2⟩ := rest h
      refine ⟨?_, fun g hg => ?_⟩
      · rcases h1 with ⟨f', hf', h⟩ | ⟨f', hf', h⟩
        · exact .inl ⟨f', by simp [hf'], h⟩
        · exact .inr ⟨f', by simp [hf'], h⟩
      · obtain ⟨f', hf', h⟩ := h2 g hg
        exact ⟨f', by simp [hf'], h⟩
    unfold reconverge at h
    split at h
    · rename_i hl
      cases h
      exact ⟨.inl ⟨f, by simp, hl, rfl⟩, fun g hg => ⟨g, by simp [hg], rfl, rfl, fun _ h => h, fun _ h => h⟩⟩
    · split at h
      · rename_i c it hc
        split at h
        · rename_i hcl
          cases h
          subst hcl
          refine ⟨.inr ⟨f, by simp, it, hc, rfl⟩, fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨f, by simp, rfl, rfl, fun x hx => (by cases hx), fun _ h => h⟩
          · exact ⟨g, by simp [hg], rfl, rfl, fun _ h => h, fun _ h => h⟩
        · exact lift h
      · exact lift h

theorem mem_after {l x : Id} : ∀ {cs : List Id}, x ∈ after l cs → x ∈ cs
  | [], h => h
  | y :: cs, h => by
    unfold after at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_of_mem _ (mem_after h)

/-- `advance` stays in the constructs of `fs`, and enters a child of `d` or a case construct. -/
theorem advance_spec {d : Dyn} {l : Id} {fs : List Frame} :
    ((advance d l fs).1 = .step d l ∨ ∃ f ∈ fs, l ∈ f.cases ∧ (advance d l fs).1 = .step f.header l) ∧
    ∀ g ∈ (advance d l fs).2, ∃ f ∈ fs, g.header = f.header ∧ g.mergeLabel = f.mergeLabel ∧
      (∀ x, g.cont = some x → f.cont = some x) ∧ ∀ l ∈ g.cases, l ∈ f.cases := by
  cases fs with
  | nil => exact ⟨.inl rfl, fun g hg => by cases hg⟩
  | cons f fs =>
    simp only [advance]
    split
    · rename_i hl
      refine ⟨.inr ⟨f, by simp, hl, rfl⟩, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨f, by simp, rfl, rfl, fun _ h => (by cases h), fun _ h => mem_after h⟩
      · exact ⟨g, by simp [hg], rfl, rfl, fun _ h => h, fun _ h => h⟩
    · exact ⟨.inl rfl, fun g hg => ⟨g, hg, rfl, rfl, fun _ h => h, fun _ h => h⟩⟩

/-- A branch only enters dynamic blocks the lane was already counted as possibly entering. -/
theorem branchTo_mayReach (d : Dyn) (pc : Nat) (cs : List Id) (m : MergeAnn) (fs : List Frame) (l : Id) :
    mayReach d pc fs (branchTo d cs m fs l).1 = true := by
  unfold branchTo
  cases h : reconverge l (openFrame d cs m fs) with
  | none =>
    rcases (advance_spec (d := d) (l := l) (fs := openFrame d cs m fs)).1 with h1 | ⟨f, hf, hl, h1⟩
    · simp only [Option.getD_none, h1]; simp [mayReach]
    · simp only [Option.getD_none, h1]; exact (mayReach_header hf).2.2 l hl
  | some r =>
    obtain ⟨d', fs'⟩ := r
    rcases (reconverge_spec h).1 with ⟨f, hf, hl, rfl⟩ | ⟨f, hf, it, hc, rfl⟩
    · exact (mayReach_header hf).1 l hl
    · exact (mayReach_header hf).2.1 l it hc

/-- A branch never makes a dynamic block reachable that was not. -/
theorem mayReach_of_branchTo (d : Dyn) (pc pc' : Nat) (cs : List Id) (m : MergeAnn) (fs : List Frame) (l : Id) :
    ∀ x, mayReach (branchTo d cs m fs l).1 pc' (branchTo d cs m fs l).2 x = true →
      mayReach d pc fs x = true := by
  have hin := branchTo_mayReach d pc cs m fs l
  have hfr : ∀ g ∈ (branchTo d cs m fs l).2, ∃ f ∈ openFrame d cs m fs, g.header = f.header ∧
      g.mergeLabel = f.mergeLabel ∧ (∀ x, g.cont = some x → f.cont = some x) ∧ ∀ l ∈ g.cases, l ∈ f.cases := by
    unfold branchTo
    cases h : reconverge l (openFrame d cs m fs) with
    | none => exact advance_spec.2
    | some r => exact (reconverge_spec h).2
  intro x
  induction x with
  | entry _ => simp [mayReach]
  | step p k ih =>
    intro hx
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hx
    rcases hx with (hx | hx) | ⟨g, hg, hh, hl⟩
    · simp [mayReach, ← hx, hin]
    · simp [mayReach, ih hx]
    · obtain ⟨f, hf, h1, -, -, h4⟩ := hfr g hg
      have := (mayReach_header (pc := pc) hf).2.2 k (h4 k hl)
      rwa [← h1, hh] at this
  | call p c k ih =>
    simp only [mayReach, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rintro (⟨h, -⟩ | h)
    · exact .inr (h ▸ hin)
    · exact .inr (ih h)
  | merge h k ih =>
    intro hx
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hx
    rcases hx with (hx | hx) | ⟨g, hg, hh, hl⟩
    · simp [mayReach, ← hx, hin]
    · simp [mayReach, ih hx]
    · obtain ⟨f, hf, h1, h2, _⟩ := hfr g hg
      have := (mayReach_header (pc := pc) hf).1 k (h2 ▸ hl)
      rwa [← h1, hh] at this
  | cont it k ih =>
    intro hx
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hx
    rcases hx with (hx | hx) | ⟨g, hg, hc⟩
    · simp [mayReach, ← hx, hin]
    · simp [mayReach, ih hx]
    · obtain ⟨f, hf, _, _, h3, _⟩ := hfr g hg
      exact (mayReach_header hf).2.1 k it (h3 _ hc)

/-- Advancing within a block only loses the calls already made. -/
theorem mayReach_mono {e : Dyn} {pc pc' : Nat} {fs : List Frame} (hp : pc ≤ pc') :
    ∀ x, mayReach e pc' fs x = true → mayReach e pc fs x = true := by
  intro x
  induction x with
  | entry _ => exact id
  | step p k ih | cont p k ih | merge p k ih =>
    simp only [mayReach, Bool.or_eq_true]
    intro h
    first
      | exact h.imp_right ih
      | exact h.imp_left (Or.imp_right ih)
  | call p k l ih =>
    simp only [mayReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.imp (And.imp_right (Nat.le_trans hp)) ih

/-- A function reaches no block of its caller, and none its caller could not reach. -/
theorem mayReach_of_enter {e : Dyn} {pc : Nat} {fs : List Frame} {l : Id} :
    ∀ x, mayReach (.call e pc l) 0 [] x = true → mayReach e pc fs x = true := by
  have hin : mayReach e pc fs (.call e pc l) = true := by simp [mayReach]
  intro x
  induction x with
  | entry _ => simp [mayReach]
  | step p k ih | cont p k ih | merge p k ih =>
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_nil, Bool.false_eq_true, or_false]
    rintro (h | h)
    · subst h; simp [hin]
    · simp [ih h]
  | call p k l' ih =>
    simp only [mayReach, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rintro (⟨h, -⟩ | h)
    · subst h; exact .inr hin
    · exact .inr (ih h)

theorem Thread.mayReach_false {th : Thread} {d : Dyn} : th.mayReach d = false ↔
    (∀ c ∈ th.calls, c.dyn ≠ d ∧ Simt.mayReach c.dyn c.pc c.stack d = false) ∧
      Simt.mayReach th.dyn th.pc th.stack d = false := by
  simp only [Thread.mayReach, Bool.or_eq_false_iff, List.any_eq_false, Bool.or_eq_true, beq_iff_eq,
    not_or, Bool.not_eq_true, ne_eq]

/-- Lane state `th` can never (again) be in dynamic block `d`. -/
def Thread.gone (d : Dyn) (th : Thread) : Prop :=
  th.running = false ∨ (th.dyn ≠ d ∧ th.mayReach d = false)

/-- Where one instruction can take a lane. -/
inductive Thread.follows (th th' : Thread) : Prop where
  /-- Onward in the same dynamic block, or finished. -/
  | stay (hd : th'.dyn = th.dyn) (hs : th'.stack = th.stack) (hc : th'.calls = th.calls)
      (hp : th.pc ≤ th'.pc) (hr : th'.running = true → th.running = true)
  | branch (cs : List Id) (m : MergeAnn) (l : Id) (hb : (th'.dyn, th'.stack) = branchTo th.dyn cs m th.stack l)
      (hc : th'.calls = th.calls) (hr : th'.running = true → th.running = true)
  | enter (l : Id) (c : CallFrame) (hd : th'.dyn = .call th.dyn th.pc l) (hp : th'.pc = 0)
      (hs : th'.stack = []) (hc : th'.calls = c :: th.calls) (cd : c.dyn = th.dyn)
      (cs : c.stack = th.stack) (cp : th.pc ≤ c.pc) (hr : th'.running = true → th.running = true)
  | leave (c : CallFrame) (hc : th.calls = c :: th'.calls) (hd : th'.dyn = c.dyn)
      (hs : th'.stack = c.stack) (hp : th'.pc = c.pc) (hr : th'.running = true → th.running = true)

/-- An instruction that only advances the program counter. -/
theorem follows_next {th th' : Thread} (hd : th'.dyn = th.dyn) (hs : th'.stack = th.stack)
    (hc : th'.calls = th.calls) (hp : th'.pc = th.pc + 1) (hr : th'.running = th.running) :
    th.follows th' := .stay hd hs hc (by omega) (by rw [hr]; exact id)

theorem gone_of_follows {d : Dyn} {th th' : Thread} (h : th.follows th') (hg : th.gone d) :
    th'.gone d := by
  have hrun : th.running = false → (th'.running = true → th.running = true) → th'.gone d :=
    fun h1 h2 => .inl (by cases hr : th'.running <;> simp_all)
  have neg : ∀ {a b : Bool}, (a = true → b = true) → b = false → a = false := by
    intro a b; cases a <;> simp_all
  rcases hg with hg | ⟨hne, hg⟩
  · cases h <;> exact hrun hg ‹_›
  obtain ⟨h1, h2⟩ := Thread.mayReach_false.mp hg
  right
  rw [Thread.mayReach_false]
  cases h with
  | stay hd hs hc hp hr =>
    rw [hd, hs, hc]
    exact ⟨hne, h1, neg (mayReach_mono hp d) h2⟩
  | branch cs m l hb hc hr =>
    have e1 : th'.dyn = (branchTo th.dyn cs m th.stack l).1 := by rw [← hb]
    have e2 : th'.stack = (branchTo th.dyn cs m th.stack l).2 := by rw [← hb]
    rw [e1, e2, hc]
    refine ⟨fun hd => ?_, h1, neg (mayReach_of_branchTo _ _ _ _ _ _ _ d) h2⟩
    have := branchTo_mayReach th.dyn th.pc cs m th.stack l
    rw [hd, h2] at this
    cases this
  | enter l c hd hp hs hc cd cs cp hr =>
    rw [hd, hp, hs, hc]
    refine ⟨fun e => ?_, fun x hx => ?_, neg (mayReach_of_enter d) h2⟩
    · rw [← e] at h2; simp [mayReach] at h2
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [cd, cs]; exact ⟨hne, neg (mayReach_mono cp d) h2⟩
      · exact h1 x hx
  | leave c hc hd hs hp hr =>
    rw [hc] at h1
    have := h1 c (by simp)
    rw [hd, hs, hp]
    exact ⟨this.1, fun x hx => h1 x (by simp [hx]), this.2⟩

theorem Res.bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => simp
  | ub r => simp

theorem enter_follows {th th' : Thread} {r : Option Id} {f : Callee} {args : List Id}
    (h : th.enter r f args = .ok th') : th.follows th' := by
  simp only [Thread.enter, Res.bind_eq_ok] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · cases h
  · cases h
    exact .enter f.entry _ rfl rfl rfl rfl rfl rfl (Nat.le_succ _) id

theorem leave_follows {th th' : Thread} {v : Option Value} (h : th.leave v = .ok th') :
    th.follows th' := by
  unfold Thread.leave at h
  split at h
  · split at h
    · cases h; exact .stay rfl rfl rfl (Nat.le_refl _) fun h => by cases h
    · cases h
  · rename_i c cs hc
    dsimp only at h
    split at h
    · cases h; exact .leave c hc rfl rfl rfl id
    · cases h; exact .leave c hc rfl rfl rfl id
    · cases h

theorem execInstr_follows {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem} {i : Instr}
    {r : Thread × Mem × List Proto} (h : execInstr mode rv th mem i = .ok r) :
    th.follows r.1 := by
  cases i <;> simp only [execInstr, Res.bind_eq_ok] at h
  case atomicCompareExchange =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact follows_next rfl rfl rfl rfl rfl
    · cases h; exact follows_next rfl rfl rfl rfl rfl
  case compositeExtract =>
    obtain ⟨v, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact follows_next rfl rfl rfl rfl rfl
    · cases h
  case «variable» =>
    split at h
    · cases h; exact follows_next rfl rfl rfl rfl rfl
    · cases h
  case convertPtrToU =>
    obtain ⟨_, -, _, -, h⟩ := h
    split at h
    · cases h; exact follows_next rfl rfl rfl rfl rfl
    · cases h
  case call =>
    obtain ⟨_, h1, h⟩ := h
    cases h; exact enter_follows h1
  all_goals first
    | (cases h; done)
    | (cases h; exact follows_next rfl rfl rfl rfl rfl)
    | (obtain ⟨_, -, h⟩ := h; cases h; exact follows_next rfl rfl rfl rfl rfl)
    | (obtain ⟨_, -, _, -, h⟩ := h; cases h; exact follows_next rfl rfl rfl rfl rfl)
    | (obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; exact follows_next rfl rfl rfl rfl rfl)
    | (obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases h; exact follows_next rfl rfl rfl rfl rfl)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact follows_next rfl rfl rfl rfl rfl)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact follows_next rfl rfl rfl rfl rfl)

theorem execTerm_follows {th th' : Thread} {b : Block Instr} (h : execTerm th b = .ok th') :
    th.follows th' := by
  unfold execTerm at h
  split at h
  · cases h; exact .branch _ b.merge _ rfl rfl id
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, _, -, h⟩ := h
    cases h; exact .branch _ b.merge _ rfl rfl id
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, _, -, h⟩ := h
    cases h; exact .branch _ b.merge _ rfl rfl id
  · exact leave_follows h
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    exact leave_follows h
  · cases h

theorem laneExec_follows {prog : Prog} {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem}
    {r : Thread × Mem × List Proto} (h : laneExec prog mode rv th mem = .ok r) :
    th.follows r.1 := by
  unfold laneExec at h
  split at h
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    cases h; exact follows_next rfl rfl rfl rfl rfl
  · exact execInstr_follows h
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨_, h1, h⟩ := h
    cases h; exact execTerm_follows h1
  · cases h

theorem follows_refl (th : Thread) : th.follows th := .stay rfl rfl rfl (Nat.le_refl _) id

/-- The number of events does not matter. -/
theorem follows_po {th th' : Thread} (h : th.follows th') (k : Nat) :
    th.follows { th' with po := k } := by
  cases h with
  | stay h1 h2 h3 h4 h5 => exact .stay h1 h2 h3 h4 h5
  | branch cs m l h1 h2 h3 => exact .branch cs m l h1 h2 h3
  | enter l c h1 h2 h3 h4 h5 h6 h7 h8 => exact .enter l c h1 h2 h3 h4 h5 h6 h7 h8
  | leave c h1 h2 h3 h4 h5 => exact .leave c h1 h2 h3 h4 h5

theorem laneStep_follows (env : Env) (prog : Prog) (t : Fin n) (rv : Oracle) (c : Core n)
    (u : Fin n) : (c.threads u).follows ((laneStep env prog t rv c).1.threads u) := by
  unfold laneStep
  split
  · exact follows_refl _
  · rename_i h
    by_cases hu : u = t
    · subst hu; simpa [setLane] using follows_po (laneExec_follows h) _
    · simpa [setLane, hu] using follows_refl _

theorem gone_runLanes {env : Env} {prog : Prog} {d : Dyn} {u : Fin n} :
    ∀ (o : List (Fin n × Oracle)) (c : Core n), (c.threads u).gone d →
      ((runLanes env prog o c).1.threads u).gone d
  | [], _, h => h
  | (t, rv) :: o, c, h => by
    unfold runLanes
    split
    · exact h
    · exact gone_runLanes o _ (gone_of_follows (laneStep_follows env prog t rv c u) h)

theorem gone_step {pol : SimtStepPolicy} {env : Env} {prog : Prog} {s s' : State n} {ev : List Emit}
    {c : Choice n} (h : step pol env prog s c = some (s', ev)) {d : Dyn} {u : Fin n}
    (hg : (s.core.threads u).gone d) : (s'.core.threads u).gone d := by
  cases c with
  | lane t rv =>
    simp only [step] at h
    split at h
    · cases h; exact gone_of_follows (laneStep_follows env prog t rv _ u) hg
    · cases h
  | arrive t =>
    simp only [step] at h
    split at h
    · cases h; exact hg
    · cases h
  | collective t o =>
    simp only [step] at h
    split at h
    · cases h; exact gone_runLanes o _ hg
    · cases h
  | group t =>
    simp only [step] at h
    split at h
    · split at h
      · split at h
        · cases h
          unfold groupStep
          split
          · dsimp only
            split
            · exact hg
            · split
              · exact hg
              · dsimp only
                split
                · exact gone_of_follows (th := s.core.threads u) (follows_next rfl rfl rfl rfl rfl) hg
                · exact hg
          · dsimp only
            split
            · exact hg
            · dsimp only
              split
              · exact gone_of_follows (th := s.core.threads u) (follows_next rfl rfl rfl rfl rfl) hg
              · exact hg
          · exact hg
        · cases h
      · cases h
    · cases h

/-- When the lanes of dynamic block `d` align, the set of participants is final: a lane outside `d`
never enters `d` in any continuation, under any policy. -/
theorem participants_stable {pol : SimtStepPolicy} {env : Env} {prog : Prog} {s s' : State n}
    {tr : List Emit} {d : Dyn} {k : Nat} (ha : s.core.aligned d k = true)
    (he : Exec pol env prog s tr s') {u : Fin n} (hu : s.core.atSite d k u = false) (k' : Nat) :
    s'.core.atSite d k' u = false := by
  have h0 : (s.core.threads u).gone d := by
    simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const] at ha
    have := ha u
    simp only [Core.atSite] at hu
    unfold Thread.gone
    cases hr : (s.core.threads u).running
    · exact .inl rfl
    · right
      by_cases hd : (s.core.threads u).dyn = d <;> simp_all
  have h1 : (s'.core.threads u).gone d := by
    induction he with
    | nil => exact h0
    | snoc c _ hs ih => exact gone_step hs ih
  rcases h1 with h | ⟨h, _⟩
  · simp [Core.atSite, h]
  · simp [Core.atSite, h]

#leanspv_verify_axioms exec_mono
#leanspv_verify_axioms cm_sub_sm
#leanspv_verify_axioms sm_sub_scf
#leanspv_verify_axioms scf_sub_sso
#leanspv_verify_axioms safe_of_safe_sso
#leanspv_verify_axioms participants_stable

end LeanSpv.Simt
