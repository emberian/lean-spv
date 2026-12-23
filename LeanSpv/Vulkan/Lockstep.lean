import LeanSpv.Simt.Progress
import LeanSpv.Vulkan.LaneRun

/-!
# Runs of a subgroup in lockstep (`LeanSpv.Vulkan.Lockstep`)

`Lock` is what holds of the lanes of a subgroup while they run in lockstep, in a program without calls. It names a
dynamic block that can go on (`Lock.progress`), and is kept when that block does (`Lock.move`). `lockstep_lanes` and
`lockstep_group` are the steps: in a subgroup whose lanes `Meets` describes, they are never undefined.
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory

variable {n : Nat} {env : Env} {prog : Prog} {M : Mem}

def callFree (prog : Prog) : Bool := prog.blocks.all fun b => b.body.all fun
  | .call .. => false
  | _ => true

/-! ## Where a step takes a lane -/

theorem execInstr_next {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem} {i : Instr}
    {r : Thread × Mem × List Proto} (hi : ∀ r f a, i ≠ .call r f a) (h : execInstr mode rv th mem i = .ok r) :
    r.1.dyn = th.dyn ∧ r.1.stack = th.stack ∧ r.1.calls = th.calls ∧ r.1.pc = th.pc + 1 := by
  cases i <;> simp only [execInstr, Res.bind_eq_ok] at h
  case atomicCompareExchange =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  case compositeExtract =>
    obtain ⟨v, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  case «variable» =>
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  case convertPtrToU =>
    obtain ⟨_, -, _, -, h⟩ := h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  case call => exact absurd rfl (hi _ _ _)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- Out of a block to one of its successors, or to the end. -/
def Leaves (b : Block Instr) (th th' : Thread) : Prop :=
  th'.running = false ∨ ∃ l ∈ b.term.succs,
    (th'.dyn, th'.stack) = branchTo th.dyn (caseTargets b.term) b.merge th.stack l ∧ th'.pc = 0

theorem execTerm_leaves {th th' : Thread} {b : Block Instr} (hc : th.calls = []) (h : execTerm th b = .ok th') :
    th'.calls = [] ∧ Leaves b th th' := by
  have go : ∀ l ∈ b.term.succs, (th.goto b l).calls = [] ∧ Leaves b th (th.goto b l) :=
    fun l hl => ⟨hc, .inr ⟨l, hl, rfl, rfl⟩⟩
  have ret : ∀ {v}, th.leave v = .ok th' → th'.calls = [] ∧ Leaves b th th' := by
    intro v h
    unfold Thread.leave at h
    rw [hc] at h
    simp only at h
    split at h <;> cases h
    exact ⟨rfl, .inl rfl⟩
  unfold execTerm at h
  split at h
  · rename_i ht; cases h; exact go _ (by simp [ht, Term.succs])
  · rename_i ht
    simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, c, -, h⟩ := h
    cases h; exact go _ (by rw [ht]; cases c <;> simp [Term.succs])
  · rename_i cs ht
    simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, v, -, h⟩ := h
    cases h
    refine go _ ?_
    rw [ht]
    split
    · rename_i c hf
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) (List.mem_of_find?_eq_some hf))
    · exact List.mem_cons_self
  · exact ret h
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨_, -, h⟩ := h
    exact ret h
  · cases h

/-- **Where one step of `laneF` takes a lane**: to the next instruction, or out of its block. -/
theorem laneF_moves {dec : Results} {rv : Oracle} {th : Thread} {r : Thread × List LaneEvent}
    (hp : callFree prog = true) (hc : th.calls = []) (h : laneF prog M dec rv th = some r) :
    r.1.calls = [] ∧ ((∃ b, siteAt prog th.dyn.label th.pc = some (.term b) ∧ Leaves b th r.1) ∨
      ((∀ b, siteAt prog th.dyn.label th.pc ≠ some (.term b)) ∧ r.1.dyn = th.dyn ∧ r.1.stack = th.stack ∧
        r.1.pc = th.pc + 1)) := by
  unfold laneF at h
  split at h
  · cases h
  · rename_i hs; cases h; exact ⟨hc, .inr ⟨by simp [hs], rfl, rfl, rfl⟩⟩
  · rename_i hs
    split at h
    · cases h
    · cases h; exact ⟨hc, .inr ⟨by simp [hs], rfl, rfl, rfl⟩⟩
  · split at h
    · cases h
    · rename_i th' m evs hx
      cases h
      unfold laneExec at hx
      split at hx
      · rename_i hs
        simp only [Res.bind_eq_ok] at hx
        obtain ⟨_, -, hx⟩ := hx
        cases hx; exact ⟨hc, .inr ⟨by simp [hs], rfl, rfl, rfl⟩⟩
      · rename_i b i hs
        have hi : ∀ r f a, i ≠ .call r f a := by
          rintro r f a rfl
          have := List.all_eq_true.mp (List.all_eq_true.mp hp b (siteAt_mem hs).1) _ (siteAt_mem hs).2
          cases this
        obtain ⟨h1, h2, h3, h4⟩ := execInstr_next hi hx
        exact ⟨h3.trans hc, .inr ⟨by simp [hs], h1, h2, h4⟩⟩
      · rename_i b hs
        simp only [Res.bind_eq_ok] at hx
        obtain ⟨t, h1, hx⟩ := hx
        cases hx
        obtain ⟨h2, h3⟩ := execTerm_leaves hc h1
        exact ⟨h2, .inl ⟨b, hs, h3⟩⟩
      · cases hx

/-! ## The invariant -/

/-- What holds of the lanes `c` of a subgroup that runs in lockstep. -/
structure Lock (prog : Prog) (c : Core n) : Prop where
  calls : ∀ t, (c.threads t).running = true → (c.threads t).calls = []
  nest  : ∀ t, (c.threads t).running = true → Nest prog (c.threads t).dyn (c.threads t).stack
  /-- Where a lane has gone past the label of a block, the others are at the same place or do not come. -/
  sync  : ∀ t u, (c.threads t).running = true → 0 < (c.threads t).pc →
    c.atSite (c.threads t).dyn (c.threads t).pc u = true ∨ (c.threads u).gone (c.threads t).dyn

theorem Lock.init {active : Fin n → Bool} {regs : Fin n → List (Id × Value)} {mem : Mem} :
    Lock prog (Simt.init prog active regs mem).core :=
  ⟨fun _ _ => rfl, fun _ _ => trivial, fun _ _ _ h => absurd h (Nat.lt_irrefl 0)⟩

theorem at_iff {c : Core n} {d : Dyn} {k : Nat} {u : Fin n} : c.atSite d k u = true ↔
    (c.threads u).running = true ∧ (c.threads u).dyn = d ∧ (c.threads u).pc = k := by
  simp only [Core.atSite, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- **Some dynamic block can go on**: all lanes that are in it, or may still come, are at one instruction. -/
theorem Lock.progress {c : Core n} (h : Lock prog c) {t₀ : Fin n} (h₀ : (c.threads t₀).running = true) :
    ∃ t, (c.threads t).running = true ∧ c.aligned (c.threads t).dyn (c.threads t).pc = true := by
  obtain ⟨t, ht, hmin⟩ := exists_least (fun t => (c.threads t).dyn.key prog)
    (l := (List.finRange n).filter fun t => (c.threads t).running) (List.ne_nil_of_mem (a := t₀) (by simp [h₀]))
  simp only [List.mem_filter, List.mem_finRange, true_and] at ht hmin
  refine ⟨t, ht, ?_⟩
  simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const]
  intro u
  cases hu : (c.threads u).running
  · rfl
  simp only [Bool.not_true, Bool.false_or]
  split
  · rename_i hd
    rw [beq_iff_eq]
    rcases Nat.eq_zero_or_pos (c.threads t).pc with h0 | h0
    · rcases Nat.eq_zero_or_pos (c.threads u).pc with h1 | h1
      · rw [h0, h1]
      · rcases h.sync u t hu h1 with h2 | h2 | h2
        · exact (at_iff.1 h2).2.2.symm
        · rw [ht] at h2; cases h2
        · exact absurd hd.symm h2.1
    · rcases h.sync t u ht h0 with h2 | h2 | h2
      · exact (at_iff.1 h2).2.2
      · rw [hu] at h2; cases h2
      · exact absurd hd h2.1
  · cases hm : (c.threads u).mayReach (c.threads t).dyn
    · rfl
    · simp only [Thread.mayReach, h.calls u hu, List.any_nil, Bool.false_or] at hm
      exact absurd (mayReach_key (h.nest u hu) _ hm) (by rw [hmin u hu]; simp)

/-- Lanes that an aligned block does not wait for do not come to it. -/
theorem aligned_gone {c : Core n} {d : Dyn} {k : Nat} (h : c.aligned d k = true) {u : Fin n}
    (hu : c.atSite d k u = false) : (c.threads u).gone d := by
  simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const] at h
  have := h u
  simp only [Core.atSite] at hu
  unfold Thread.gone
  cases hr : (c.threads u).running
  · exact .inl rfl
  · right
    by_cases hd : (c.threads u).dyn = d <;> simp_all

/-- **A step of an aligned block keeps the invariant.** -/
theorem Lock.move {c c' : Core n} {dec : Fin n → Results} (hp : callFree prog = true) (h : Lock prog c) {d : Dyn} {k : Nat}
    (hal : c.aligned d k = true)
    (h1 : ∀ u, c.atSite d k u = true → ∃ rv es, laneF prog M (dec u) rv (c.threads u) = some (c'.threads u, es))
    (h2 : ∀ u, c.atSite d k u = false → c'.threads u = c.threads u) : Lock prog c' := by
  -- what a lane that has moved has done
  have moved : ∀ {u}, c.atSite d k u = true → (c'.threads u).running = true → (c'.threads u).calls = [] ∧
      Nest prog (c'.threads u).dyn (c'.threads u).stack ∧ (0 < (c'.threads u).pc →
        (∀ b, siteAt prog d.label k ≠ some (.term b)) ∧ (c'.threads u).dyn = d ∧ (c'.threads u).pc = k + 1) := by
    intro u hu hr
    obtain ⟨hru, hd, hk⟩ := at_iff.1 hu
    obtain ⟨rv, es, hF⟩ := h1 u hu
    obtain ⟨hc, hm⟩ := laneF_moves hp (h.calls u hru) hF
    refine ⟨hc, ?_⟩
    rw [hd, hk] at hm
    rcases hm with ⟨b, hs, hm⟩ | ⟨hs, e1, e2, e3⟩
    · rcases hm with hm | ⟨l, hl, he, h0⟩
      · simp only at hm; rw [hr] at hm; cases hm
      · have hb : prog.block? (c.threads u).dyn.label = some b := by
          rw [hd]
          unfold siteAt at hs
          split at hs
          · cases hs
          · rename_i b' hb'
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · split at hs <;> cases hs
                exact hb'
        have hn := branchTo_nest hb hl (h.nest u hru)
        rw [← he] at hn
        exact ⟨hn, fun h => by simp only at h0; omega⟩
    · simp only at e1 e2 e3
      rw [e1, e2]
      exact ⟨by rw [← hd]; exact h.nest u hru, fun _ => ⟨hs, rfl, e3⟩⟩
  refine ⟨fun u hr => ?_, fun u hr => ?_, fun t u hr h0 => ?_⟩
  · cases hu : c.atSite d k u
    · rw [h2 u hu] at hr ⊢; exact h.calls u hr
    · exact (moved hu hr).1
  · cases hu : c.atSite d k u
    · rw [h2 u hu] at hr ⊢; exact h.nest u hr
    · exact (moved hu hr).2.1
  · cases ht : c.atSite d k t
    · -- `t` has not moved
      rw [h2 t ht] at hr h0 ⊢
      rcases h.sync t u hr h0 with hx | hx
      · cases hu : c.atSite d k u
        · left; rw [at_iff, h2 u hu]; exact at_iff.1 hx
        · exfalso
          have e1 := at_iff.1 hx
          have e2 := at_iff.1 hu
          rw [Bool.eq_false_iff] at ht
          exact ht (at_iff.2 ⟨hr, e1.2.1.symm.trans e2.2.1, e1.2.2.symm.trans e2.2.2⟩)
      · right
        cases hu : c.atSite d k u
        · rw [h2 u hu]; exact hx
        · obtain ⟨rv, es, hF⟩ := h1 u hu
          exact gone_of_follows (laneF_follows hF) hx
    · -- `t` has gone on in the block, and so have the others that were there
      obtain ⟨hs, e1, e2⟩ := (moved ht hr).2.2 h0
      cases hu : c.atSite d k u
      · right; rw [e1, h2 u hu]; exact aligned_gone hal hu
      · obtain ⟨hru, hd, hk⟩ := at_iff.1 hu
        obtain ⟨rv, es, hF⟩ := h1 u hu
        obtain ⟨-, hm⟩ := laneF_moves hp (h.calls u hru) hF
        rw [hd, hk] at hm
        rcases hm with ⟨b, hs', -⟩ | ⟨-, g1, -, g3⟩
        · exact absurd hs' (hs b)
        · cases hr' : (c'.threads u).running
          · exact .inr (.inl hr')
          · exact .inl (at_iff.2 ⟨hr', g1.trans e1.symm, g3.trans e2.symm⟩)

/-! ## Steps -/

theorem lane_events_append {tr ev : List Emit} {θ : ThreadId} :
    (ofThread (tr ++ ev) θ).map erase = (ofThread tr θ).map erase ++ (ofThread ev θ).map erase := by
  rw [ofThread_append, List.map_append]

/-- Lanes that execute one after another, each at an instruction of its own. -/
theorem runLanes_free (hf : env.memMode = .free) {dec : Fin n → Results} : ∀ (o : List (Fin n × Oracle)) (c : Core n),
    (o.map (·.1)).Nodup → c.ub = none → SameShape c.mem M →
    (∀ x ∈ o, (c.threads x.1).running = true ∧ ¬ Meeting prog (here (c.threads x.1)) ∧
      ∃ r, laneF prog M (dec x.1) x.2 (c.threads x.1) = some r) →
    (runLanes env prog o c).1.ub = none ∧ SameShape (runLanes env prog o c).1.mem M ∧
    (∀ x ∈ o, laneF prog M (dec x.1) x.2 (c.threads x.1) =
      some ((runLanes env prog o c).1.threads x.1, (ofThread (runLanes env prog o c).2 (env.tid x.1)).map erase)) ∧
    ∀ u, u ∉ o.map (·.1) → (runLanes env prog o c).1.threads u = c.threads u ∧
      ofThread (runLanes env prog o c).2 (env.tid u) = []
  | [], c, _, hu, hM, _ => ⟨hu, hM, fun _ h => (by cases h), fun _ _ => ⟨rfl, rfl⟩⟩
  | (t, rv) :: o, c, hn, hu, hM, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hr, hm, r, hF⟩ := h (t, rv) (by simp)
    obtain ⟨g1, g2, g3, g4⟩ := laneStep_free (env := env) hf hM hr hm hF
    have ne : ∀ x ∈ o, x.1 ≠ t := fun x hx e => hn.1 (by rw [← e]; exact List.mem_map_of_mem (f := (·.1)) hx)
    have old : ∀ x ∈ o, (laneStep env prog t rv c).1.threads x.1 = c.threads x.1 := fun x hx => (g4 x.1 (ne x hx)).1
    obtain ⟨i1, i2, i3, i4⟩ := runLanes_free hf o (laneStep env prog t rv c).1 hn.2 (g1.trans hu) g2 fun x hx => by
      rw [old x hx]; exact h x (by simp [hx])
    have he : runLanes env prog ((t, rv) :: o) c = ((runLanes env prog o (laneStep env prog t rv c).1).1,
        (laneStep env prog t rv c).2 ++ (runLanes env prog o (laneStep env prog t rv c).1).2) := by
      simp [runLanes, hu]
    rw [he]
    refine ⟨i1, i2, fun x hx => ?_, fun u hu' => ?_⟩
    · rw [lane_events_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · have := i4 t hn.1
        simp only [this.1, this.2, List.map_nil, List.append_nil, hF, g3]
      · have := i3 x hx
        rw [old x hx] at this
        have h0 := (g4 x.1 (ne x hx)).2
        simp only [this, h0, List.map_nil, List.nil_append]
    · simp only [List.map_cons, List.mem_cons, not_or] at hu'
      have h1 := i4 u hu'.2
      have h2 := g4 u hu'.1
      exact ⟨h1.1.trans h2.1, by rw [ofThread_append, h1.2, h2.2]; rfl⟩

section
variable {dec : Fin n → Results} {th₀ : Fin n → Thread} {part : Dyn × Nat → Fin n → Bool} {s : State n} {tr : List Emit}
  {o : Fin n → Nat → Oracle} {k : Fin n → Nat}

theorem isPermOf_refl {α : Type} [BEq α] [LawfulBEq α] (l : List α) : isPermOf l l = true := isPermOf_iff.2 (.refl _)

/-- **An aligned block at an instruction of the lanes' own** executes it in lockstep, with any oracle values. -/
theorem lockstep_lanes (hf : env.memMode = .free) (hm : Meets env prog M dec th₀ part)
    (h : Runs env prog M dec th₀ part tr s.core o k) {t : Fin n} (ht : (s.core.threads t).running = true)
    (hal : s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true)
    (hnm : ¬ Meeting prog (here (s.core.threads t))) (rv : Fin n → Oracle) :
    ∃ c s' ev, step Lockstep env prog s c = some (s', ev) ∧ wgSite prog s c = [] ∧ s'.core.ub = none ∧
      (∀ u, s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc u = true →
        laneF prog M (dec u) (rv u) (s.core.threads u) =
          some (s'.core.threads u, (ofThread ev (env.tid u)).map erase)) ∧
      ∀ u, s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc u = false →
        s'.core.threads u = s.core.threads u ∧ ofThread ev (env.tid u) = [] := by
  let A := s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc
  let order := (lanes A).map fun u => (u, rv u)
  have ho : order.map (·.1) = lanes A := by simp [order, List.map_map, Function.comp_def]
  have hmem : ∀ x ∈ order, A x.1 = true ∧ x.2 = rv x.1 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨mem_lanes.mp hu, rfl⟩
  obtain ⟨h1, -, h3, h4⟩ := runLanes_free (env := env) hf (dec := dec) order s.core (ho ▸ lanes_nodup _) h.defined h.shape
    fun x hx => by
      obtain ⟨hr, hd, hk⟩ := at_iff.1 (hmem x hx).1
      refine ⟨hr, ?_, h.next hm x.1 x.2 hr⟩
      show ¬ Meeting prog ((s.core.threads x.1).dyn, (s.core.threads x.1).pc)
      rw [hd, hk]; exact hnm
  refine ⟨.collective t order, ⟨(runLanes env prog order s.core).1, s.synced⟩, (runLanes env prog order s.core).2, ?_, rfl,
    h1, fun u hu => ?_, fun u hu => h4 u ?_⟩
  · simp only [step]
    rw [ite_eq_left]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨h.defined, ht⟩, hnm⟩, ?_⟩, hal⟩, by rw [ho]; exact isPermOf_refl _⟩
    cases hx : classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc <;> rfl
  · exact h3 (u, rv u) (List.mem_map_of_mem (f := fun u => (u, rv u)) (mem_lanes.mpr hu))
  · rw [ho, mem_lanes]; simp only [A, hu]; simp

/-- **An aligned block at a subgroup instruction** executes it. Its lanes are those that ever come there. -/
theorem lockstep_group (hf : env.memMode = .free) (hm : Meets env prog M dec th₀ part)
    (h : Runs env prog M dec th₀ part tr s.core o k) {t : Fin n} (ht : (s.core.threads t).running = true)
    (hal : s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true)
    (hx : Meeting prog (here (s.core.threads t))) :
    ∃ s' ev, ∃ rv : Fin n → Oracle, step Lockstep env prog s (.group t) = some (s', ev) ∧ s'.core.ub = none ∧
      s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc = part (here (s.core.threads t)) ∧
      (∀ u, s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc u = true →
        laneF prog M (dec u) (rv u) (s.core.threads u) =
          some (s'.core.threads u, (ofThread ev (env.tid u)).map erase)) ∧
      ∀ u, s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc u = false →
        s'.core.threads u = s.core.threads u ∧ ofThread ev (env.tid u) = [] := by
  have hsite : ∃ b i, siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = some (.instr b i) ∧ i.cls = .subgroup := by
    unfold Meeting classAt here at hx
    split at hx
    · cases hx
    · cases hx
    · rename_i b i hs; exact ⟨b, i, hs, hx⟩
    · cases hx
  obtain ⟨b, i, hs, hc⟩ := hsite
  have hst : ∀ pol, step pol env prog s (.group t) = some
      ({ s with core := (groupStep env i (s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc) s.core).1 },
        (groupStep env i (s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc) s.core).2) := by
    intro pol
    simp only [step, h.defined, ht, hal, hs, hc, Option.isNone_none, Bool.and_self, ite_true]
  obtain ⟨A, rv, h1, h2, h3, h4⟩ := h.step hm hf (hst SSO)
  obtain ⟨h5, h6⟩ := h3 t rfl
  subst h6
  exact ⟨_, _, rv, hst Lockstep, h4.defined, h5, h1, h2⟩

end

#leanspv_verify_axioms Lock.progress
#leanspv_verify_axioms Lock.move
#leanspv_verify_axioms lockstep_lanes
#leanspv_verify_axioms lockstep_group

end LeanSpv.Vulkan
