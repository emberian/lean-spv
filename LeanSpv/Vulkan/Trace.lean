import LeanSpv.Vulkan.Dispatch

/-!
# What a subgroup's trace looks like (`LeanSpv.Vulkan.Trace`)

Facts about the events of one subgroup under `SSO`, proved by following the execution: each lane numbers
its events `0, 1, 2, …` in the order of the trace (`trace_po`), only existing lanes emit events
(`trace_thread`), and every barrier event has the scopes and semantics of a barrier of the program
(`trace_barrier`). `ordinal_getElem` and `barrier_exists` turn this into: the workgroup barriers of a lane
have the ordinals `0, 1, 2, …`.
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory

variable {n : Nat} {env : Env} {prog : Prog}

/-! ## Lane-local facts -/

theorem execInstr_po {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem} {i : Instr}
    {r : Thread × Mem × List Proto} (h : execInstr mode rv th mem i = .ok r) :
    r.1.po = th.po ∧ r.1.running = th.running := by
  cases i <;> simp only [execInstr, Res.bind_eq_ok] at h
  case atomicCompareExchange =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact ⟨rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl⟩
  case compositeExtract =>
    obtain ⟨v, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact ⟨rfl, rfl⟩
    · cases h
  case «variable» => split at h <;> cases h; exact ⟨rfl, rfl⟩
  case convertPtrToU =>
    obtain ⟨_, -, _, -, h⟩ := h
    split at h <;> cases h; exact ⟨rfl, rfl⟩
  case call =>
    obtain ⟨_, h1, h⟩ := h
    simp only [Thread.enter, Res.bind_eq_ok] at h1
    obtain ⟨_, -, h1⟩ := h1
    split at h1 <;> cases h1; cases h; exact ⟨rfl, rfl⟩
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)

theorem leave_po {th th' : Thread} {v : Option Value} (h : th.leave v = .ok th') :
    th'.po = th.po ∧ (th'.running = true → th.running = true) := by
  unfold Thread.leave at h
  split at h
  · split at h <;> cases h; exact ⟨rfl, fun h => (by cases h)⟩
  · dsimp only at h
    split at h <;> cases h <;> exact ⟨rfl, id⟩

theorem laneExec_po {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem}
    {r : Thread × Mem × List Proto} (h : laneExec prog mode rv th mem = .ok r) :
    r.1.po = th.po ∧ (r.1.running = true → th.running = true) := by
  unfold laneExec at h
  split at h
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h; exact ⟨rfl, id⟩
  · have := execInstr_po h; exact ⟨this.1, fun h => this.2 ▸ h⟩
  · simp only [Res.bind_eq_ok] at h
    obtain ⟨th', h1, h⟩ := h
    cases h
    unfold execTerm at h1
    split at h1
    · cases h1; exact ⟨rfl, id⟩
    · simp only [Res.bind_eq_ok] at h1; obtain ⟨_, -, _, -, h1⟩ := h1; cases h1; exact ⟨rfl, id⟩
    · simp only [Res.bind_eq_ok] at h1; obtain ⟨_, -, _, -, h1⟩ := h1; cases h1; exact ⟨rfl, id⟩
    · exact leave_po h1
    · simp only [Res.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1; exact leave_po h1
    · cases h1
  · cases h

/-! ## Steps under `SSO` -/

/-- An `SSO` step is a step of one running lane, or of a subgroup instruction. -/
theorem sso_step {s s' : State n} {ev : List Emit} {c : Choice n}
    (h : step SSO env prog s c = some (s', ev)) :
    (∃ t rv, c = .lane t rv ∧ (s.core.threads t).running = true ∧ s'.core = (laneStep env prog t rv s.core).1 ∧
      ev = (laneStep env prog t rv s.core).2) ∨
    (∃ t b i, c = .group t ∧ i.cls = .subgroup ∧
      siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = some (.instr b i) ∧
      s'.core = (groupStep env i (s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc) s.core).1 ∧
      ev = (groupStep env i (s.core.atSite (s.core.threads t).dyn (s.core.threads t).pc) s.core).2) := by
  have mode_ne : ∀ x, SSO.mode x = .independent ∨ x = .subgroup := by
    intro x; cases x <;> simp [SSO, SimtStepPolicy.mode]
  cases c with
  | lane t rv =>
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      cases h; exact .inl ⟨t, rv, rfl, hen.1.2, rfl, rfl⟩
    · cases h
  | arrive t =>
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq] at hen
      have hm := hen.1.1.2
      rcases mode_ne (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) with hx | hx
      · rw [hx] at hm; cases hm
      · rw [hx] at hm; cases hm
    · cases h
  | collective t o =>
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hen
      rcases mode_ne (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) with hx | hx
      · have := hen.1.1.2; rw [hx] at this; cases this
      · exact absurd hx hen.1.1.1.2
    · cases h
  | group t =>
    simp only [step] at h
    split at h
    · split at h
      · rename_i b i hsite
        split at h
        · rename_i hcls; cases h; exact .inr ⟨t, b, i, rfl, hcls, hsite, rfl, rfl⟩
        · cases h
      · cases h
    · cases h

/-- The thread and index of an event, and the barrier it comes from. -/
structure EventOk (env : Env) (prog : Prog) (n : Nat) (s₀ : State n) (e : Emit) : Prop where
  thread : ∃ t : Fin n, e.thread = env.tid t ∧ (s₀.core.threads t).running = true
  barrier : ∀ d x, e.kind = .controlBarrier d x → ∃ b ∈ prog.blocks,
    .controlBarrier x e.memScope e.memSem ∈ b.body

/-- The events of thread `θ`. -/
def ofThread (tr : List Emit) (θ : ThreadId) : List Emit := tr.filter fun e => e.thread == θ

theorem ofThread_append (tr tr' : List Emit) (θ : ThreadId) :
    ofThread (tr ++ tr') θ = ofThread tr θ ++ ofThread tr' θ := List.filter_append ..

theorem tid_inj {t u : Nat} (h : env.tid t = env.tid u) : t = u := by
  simp only [Env.tid, ThreadId.mk.injEq] at h; exact h.2.2.2

theorem siteAt_mem {l : Id} {pc : Nat} {b : Block Instr} {i : Instr}
    (h : siteAt prog l pc = some (.instr b i)) : b ∈ prog.blocks ∧ i ∈ b.body := by
  unfold siteAt at h
  split at h
  · cases h
  rename_i b' hb
  split at h
  · cases h
  split at h
  · rename_i hi
    cases h
    exact ⟨List.mem_of_find?_eq_some hb, List.mem_of_getElem? hi⟩
  · split at h <;> cases h

theorem lanes_filter_eq (act : Fin n → Bool) (t : Fin n) :
    (lanes act).filter (fun u => u == t) = if act t = true then [t] else [] := by
  have hn := lanes_nodup act
  by_cases h : act t = true
  · rw [ite_eq_left h]
    have hm := mem_lanes.mpr h
    generalize lanes act = l at hn hm
    induction l with
    | nil => cases hm
    | cons a l ih =>
      rw [List.nodup_cons] at hn
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
        intro x hx hxt
        simp only [beq_iff_eq] at hxt
        exact hn.1 (hxt ▸ hx)
      · rw [List.filter_cons_of_neg (by simp; rintro rfl; exact hn.1 hm)]
        exact ih hn.2 hm
  · rw [ite_eq_right h, List.filter_eq_nil_iff]
    intro x hx hxt
    simp only [beq_iff_eq] at hxt
    exact h (hxt ▸ mem_lanes.mp hx)

theorem ofThread_emits (t u : Fin n) (po : Nat) (evs : List Proto) :
    ofThread (emits env u po evs) (env.tid t) = if t = u then emits env u po evs else [] := by
  unfold ofThread
  split
  · rename_i h; subst h
    rw [List.filter_eq_self]
    intro e he; simp [(emits_mem he).1]
  · rename_i h
    rw [List.filter_eq_nil_iff]
    intro e he
    rw [(emits_mem he).1]
    simpa using fun e => h (Fin.ext (tid_inj e).symm)

theorem emits_po (t : Fin n) (po : Nat) (evs : List Proto) :
    (emits env t po evs).map (·.poIndex) = List.range' po evs.length := by
  apply List.ext_getElem
  · simp [emits]
  · intro i h1 h2; simp [emits]

/-- One step: event numbers continue, events are well-formed, and no lane starts running. -/
theorem step_trace {s s' : State n} {ev : List Emit} {c : Choice n}
    (h : step SSO env prog s c = some (s', ev)) (t : Fin n) :
    (s.core.threads t).po ≤ (s'.core.threads t).po ∧
    (ofThread ev (env.tid t)).map (·.poIndex) =
      List.range' (s.core.threads t).po ((s'.core.threads t).po - (s.core.threads t).po) ∧
    ((s'.core.threads t).running = true → (s.core.threads t).running = true) := by
  rcases sso_step h with ⟨u, rv, -, -, hc, rfl⟩ | ⟨u, b, i, -, hcls, -, hc, rfl⟩
  · rw [hc]
    unfold laneStep
    split
    · simp [ofThread]
    · rename_i th mem evs hx
      have hp : th.po = _ ∧ (th.running = true → _) := laneExec_po hx
      simp only [ofThread_emits]
      by_cases hu : t = u
      · subst hu
        simp only [setLane, ite_true, emits_po, hp.1, Nat.add_sub_cancel_left]
        exact ⟨Nat.le_add_right .., trivial, hp.2⟩
      · simp [setLane, hu]
  · rw [hc]
    cases i <;> try cases hcls
    · simp only [groupStep]
      split
      · simp [ofThread]
      · split
        · simp [ofThread]
        · simp only [ofThread, List.filter_nil, List.map_nil]
          split <;> simp [Thread.def_]
    · rename_i exec mem sem
      simp only [groupStep]
      generalize hact : s.core.atSite _ _ = act
      split
      · simp [ofThread]
      simp only [ofThread, List.filter_map]
      have hf : (lanes act).filter ((fun e : Emit => e.thread == env.tid t) ∘ fun (u : Fin n) =>
          { thread := env.tid u, poIndex := (s.core.threads u).po,
            kind := .controlBarrier s.core.barriers exec, memScope := mem, memSem := sem }) =
          (lanes act).filter (fun u => u == t) := by
        apply List.filter_congr
        intro u _
        simp only [Function.comp]
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        exact ⟨fun h => Fin.ext (tid_inj h), fun h => h ▸ rfl⟩
      rw [hf, lanes_filter_eq]
      by_cases ha : act t = true
      · simp [ha]
      · simp [ha]

theorem step_events {s s' : State n} {ev : List Emit} {c : Choice n}
    (h : step SSO env prog s c = some (s', ev)) : ∀ e ∈ ev, EventOk env prog n s e := by
  intro e he
  rcases sso_step h with ⟨u, rv, -, hr, -, rfl⟩ | ⟨u, b, i, -, hcls, hsite, -, rfl⟩
  · have hk := laneStep_kind (env := env) (prog := prog) u rv s.core
    unfold laneStep at he
    split at he
    · cases he
    · rename_i hx
      obtain ⟨h1, a, ha⟩ := emits_mem he
      exact ⟨⟨u, h1, hr⟩, fun d x hd => absurd hd (laneExec_kind hx _ ha d x)⟩
  · cases i <;> try cases hcls
    · simp only [groupStep] at he
      split at he
      · cases he
      · split at he <;> cases he
    · simp only [groupStep] at he
      split at he
      · cases he
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp he
      have hact := mem_lanes.mp hu'
      simp only [Core.atSite, Bool.and_eq_true] at hact
      refine ⟨⟨u', rfl, hact.1.1⟩, fun d x hd => ?_⟩
      cases hd
      exact ⟨b, siteAt_mem hsite⟩

/-! ## Traces -/

theorem range'_glue {a b c : Nat} (h : a ≤ b) (h' : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  have := List.range'_append_1 (s := a) (m := b - a) (n := c - b)
  rw [show a + (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at this
  exact this

/-- Each lane numbers its events consecutively, in the order of the trace. -/
theorem trace_po {s s' : State n} {tr : List Emit} (h : Simt.Exec SSO env prog s tr s') (t : Fin n) :
    (s.core.threads t).po ≤ (s'.core.threads t).po ∧
    (ofThread tr (env.tid t)).map (·.poIndex) =
      List.range' (s.core.threads t).po ((s'.core.threads t).po - (s.core.threads t).po) ∧
    ((s'.core.threads t).running = true → (s.core.threads t).running = true) := by
  induction h with
  | nil => simp [ofThread]
  | snoc c _ hs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := step_trace hs t
    refine ⟨Nat.le_trans h1 g1, ?_, fun h => h3 (g3 h)⟩
    rw [ofThread_append, List.map_append, h2, g2]
    exact range'_glue h1 g1

theorem trace_events {s s' : State n} {tr : List Emit} (h : Simt.Exec SSO env prog s tr s') :
    ∀ e ∈ tr, EventOk env prog n s e := by
  induction h with
  | nil => simp
  | snoc c hx hs ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · obtain ⟨⟨t, h1, h2⟩, h3⟩ := step_events hs e he
      exact ⟨⟨t, h1, (trace_po hx t).2.2 h2⟩, h3⟩

/-! ## Ordinals of barriers -/

/-- Event numbers increase strictly along the events of a lane. -/
theorem po_sorted {s s' : State n} {tr : List Emit} (h : Simt.Exec SSO env prog s tr s') (t : Fin n) :
    (ofThread tr (env.tid t)).Pairwise fun a b => a.poIndex < b.poIndex := by
  have := (trace_po h t).2.1
  rw [← List.pairwise_map (f := fun e : Emit => e.poIndex) (R := (· < ·)), this]
  exact List.pairwise_lt_range'

theorem countP_sorted {l : List Emit} (h : l.Pairwise fun a b => a.poIndex < b.poIndex) :
    ∀ (k : Nat) (hk : k < l.length), l.countP (fun x => decide (x.poIndex < l[k].poIndex)) = k := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    intro k hk
    cases k with
    | zero =>
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.getElem_cons_zero, decide_eq_true_eq, Nat.not_lt]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (h.1 x hx)
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [List.getElem_cons_succ]
      rw [List.countP_cons_of_pos (by simpa using h.1 _ (List.getElem_mem hk)), ih h.2 k hk]

/-- The `k`-th workgroup barrier of a lane has ordinal `k`. -/
theorem barrier_exists {s s' : State n} {tr : List Emit} (h : Simt.Exec SSO env prog s tr s') (t : Fin n)
    {k : Nat} (hk : k < wgBarriers tr (env.tid t)) :
    ∃ e ∈ tr, e.thread = env.tid t ∧ isWgBarrier e.kind = true ∧ Dispatch.ordinal tr e = k := by
  let l := (ofThread tr (env.tid t)).filter fun e => isWgBarrier e.kind
  have hl : l.length = wgBarriers tr (env.tid t) := by
    simp only [l, ofThread, wgBarriers, List.filter_filter, List.countP_eq_length_filter]
    congr 1; apply List.filter_congr; intro x _; exact Bool.and_comm _ _
  have hs : l.Pairwise fun a b => a.poIndex < b.poIndex := (po_sorted h t).filter _
  have hk' : k < l.length := hl ▸ hk
  have hm := List.getElem_mem hk'
  simp only [l, ofThread, List.mem_filter, beq_iff_eq] at hm
  refine ⟨l[k], hm.1.1, hm.1.2, hm.2, ?_⟩
  refine Eq.trans ?_ (countP_sorted hs k hk')
  simp only [Dispatch.ordinal, l, ofThread, List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h2⟩, h1.trans hm.1.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3.trans hm.1.2.symm, h2⟩, h1⟩

theorem ordinal_le {tr : List Emit} (e : Emit) : Dispatch.ordinal tr e ≤ wgBarriers tr e.thread := by
  unfold Dispatch.ordinal wgBarriers
  apply List.countP_mono_left
  intro x _ h
  simp only [Bool.and_eq_true] at h ⊢
  exact h.1

/-- Ordinals do not decrease along a thread, … -/
theorem ordinal_mono {tr : List Emit} {a b : Emit} (ht : a.thread = b.thread)
    (hp : a.poIndex ≤ b.poIndex) : Dispatch.ordinal tr a ≤ Dispatch.ordinal tr b := by
  unfold Dispatch.ordinal
  apply List.countP_mono_left
  intro x _ h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1.trans ht, h.1.2⟩, by omega⟩

/-- … and increase at a workgroup barrier. -/
theorem ordinal_lt {tr : List Emit} {a b : Emit} (ha : a ∈ tr) (hw : isWgBarrier a.kind = true)
    (ht : a.thread = b.thread) (hp : a.poIndex < b.poIndex) :
    Dispatch.ordinal tr a < Dispatch.ordinal tr b := by
  unfold Dispatch.ordinal
  have h1 : ∀ x : Emit, (x.thread == a.thread && isWgBarrier x.kind && decide (x.poIndex < a.poIndex)) = true →
      (x.thread == b.thread && isWgBarrier x.kind && decide (x.poIndex < b.poIndex)) = true := by
    intro x h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1.trans ht, h.1.2⟩, by omega⟩
  induction tr with
  | nil => cases ha
  | cons y tr ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have hle := List.countP_mono_left (l := tr) (fun x _ => h1 x)
      have e1 : (a.thread == a.thread && isWgBarrier a.kind && decide (a.poIndex < a.poIndex)) = false := by
        simp
      have e2 : (a.thread == b.thread && isWgBarrier a.kind && decide (a.poIndex < b.poIndex)) = true := by
        simp [ht, hw, hp]
      simp only [e1, e2, ite_true, Bool.false_eq_true, ite_false]
      omega
    · have := ih ha
      have hy := h1 y
      split <;> split <;> simp_all <;> omega

#leanspv_verify_axioms trace_po
#leanspv_verify_axioms trace_events
#leanspv_verify_axioms barrier_exists

end LeanSpv.Vulkan
