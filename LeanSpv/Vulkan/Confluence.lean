import LeanSpv.Vulkan.Trace

/-!
# Barrier epochs of a dispatch (`LeanSpv.Vulkan.Confluence`)

The events of a dispatch are divided into stages: host writes, then for each invocation the epochs between
its workgroup barriers, then host reads (`Dispatch.stage`). `epoch_disjoint_dispatch_raceFree_and_deterministic`
says that a kernel whose invocations conflict on memory only across stages is race-free, and that every
read returns what the last write of an earlier stage wrote, in all executions the memory model allows.
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec

/-! ## Conditions on the program -/

/-- `OpControlBarrier(Workgroup, Workgroup, AcquireRelease | …)`, if it is a workgroup barrier at all. -/
def Instr.fullBarrier : Instr → Bool
  | .controlBarrier .workgroup m s => m == .workgroup && s.hasAcq && s.hasRel
  | _ => true

/-- Has the flag `f`, if it is a workgroup barrier. -/
def Instr.barrierHas (f : MemSemMask) : Instr → Bool
  | .controlBarrier .workgroup _ s => s.has f
  | _ => true

def allInstrs (prog : Prog) (p : Instr → Bool) : Bool := prog.blocks.all fun b => b.body.all p

theorem allInstrs_barrier {prog : Prog} {p : Instr → Bool} (h : allInstrs prog p = true) {b : Block Instr}
    (hb : b ∈ prog.blocks) {i : Instr} (hi : i ∈ b.body) : p i = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h b hb) i hi

namespace Dispatch

variable (D : Dispatch) (R : D.Runs)

/-- The shader's events, each with its stage. -/
def staged : List (Emit × Nat) := (List.finRange D.numWg).flatMap fun w =>
  (List.finRange D.sgPerWg).flatMap fun g =>
    (R.trace w g).map fun e => (renumber (R.trace w g) e, ordinal (R.trace w g) e + 1)

theorem staged_fst : (D.staged R).map (·.1) = D.shader R := by
  simp [staged, shader, List.map_flatMap, List.map_map, Function.comp_def]

theorem staged_length : (D.staged R).length = (D.shader R).length := by
  rw [← staged_fst, List.length_map]

/-- Is event `i` one of the shader's? -/
def IsShader (i : Nat) : Prop := D.pre.length ≤ i ∧ i < D.pre.length + (D.shader R).length

instance (i : Nat) : Decidable (D.IsShader R i) := by unfold IsShader; infer_instance

/-- Stage of event `i`: 0 for the host before the dispatch; for a shader event, one more than the number
of workgroup barriers its invocation has executed before it; and a stage later than all of these for the
host after the dispatch. -/
def stage (i : Nat) : Nat :=
  if i < D.pre.length then 0
  else match (D.staged R)[i - D.pre.length]? with
    | some p => p.2
    | none => (D.shader R).length + 2

theorem pre_length : D.pre.length = D.hostWrites.length + 2 := by simp [pre, hostEvents]

end Dispatch

/-! ## The events of the graph -/

section
variable {D : Dispatch} {R : D.Runs} {ex : Memory.Exec}

theorem size_graph (h : ex.events = toGraph (D.graph R)) : ex.size = (D.graph R).length := by
  simp [Memory.Exec.size, h, toGraph]

/-- An emitted event as event `i` of a graph. -/
def asEvent (i : Nat) (e : Emit) : MemEvent :=
  { eid := i, thread := e.thread, poIndex := e.poIndex, kind := e.kind, memScope := e.memScope,
    memSem := e.memSem, isPriv := e.isPriv }

theorem ev_graph (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < (D.graph R).length) :
    ex.ev i = asEvent i (D.graph R)[i] := by
  simp [Memory.Exec.ev, h, toGraph, hi, asEvent]

theorem graph_length : (D.graph R).length = D.pre.length + (D.shader R).length + (D.post R.out).length := by
  simp [Dispatch.graph, Nat.add_assoc]

theorem post_length : (D.post R.out).length = D.cells.length + 2 := by
  simp [Dispatch.post, Dispatch.hostEvents]

theorem ev_pre (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < D.pre.length) :
    ex.ev i = asEvent i D.pre[i] := by
  have hl := graph_length (R := R)
  rw [ev_graph h (by omega)]
  simp only [Dispatch.graph]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]

theorem ev_shader (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < (D.shader R).length) :
    ex.ev (D.pre.length + i) = asEvent (D.pre.length + i) (D.shader R)[i] := by
  have hl := graph_length (R := R)
  rw [ev_graph h (by omega)]
  simp only [Dispatch.graph]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem ev_post (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < (D.post R.out).length) :
    ex.ev (D.pre.length + (D.shader R).length + i) =
      asEvent (D.pre.length + (D.shader R).length + i) (D.post R.out)[i] := by
  have hl := graph_length (R := R)
  rw [ev_graph h (by omega)]
  simp only [Dispatch.graph]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Event `i` is the event `e` of subgroup `g` of workgroup `w`. -/
structure ShaderEvent (D : Dispatch) (R : D.Runs) (ex : Memory.Exec) (i : Nat) (w : Fin D.numWg)
    (g : Fin D.sgPerWg) (e : Emit) : Prop where
  mem : e ∈ R.trace w g
  ev : ex.ev i = asEvent i (Dispatch.renumber (R.trace w g) e)
  stage : D.stage R i = Dispatch.ordinal (R.trace w g) e + 1
  lt : i < ex.size

theorem shaderEvent (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : D.IsShader R i) :
    ∃ w g e, ShaderEvent D R ex i w g e := by
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨j, rfl⟩ : ∃ j, i = D.pre.length + j := ⟨i - D.pre.length, by omega⟩
  have hj : j < (D.shader R).length := by omega
  have hj' : j < (D.staged R).length := by rw [D.staged_length]; exact hj
  have hm := List.getElem_mem hj'
  have hf : (D.shader R)[j] = (D.staged R)[j].1 := by simp [← D.staged_fst R]
  generalize hp : (D.staged R)[j] = p at hm hf
  simp only [Dispatch.staged, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨w, -, g, -, e, he, rfl⟩ := hm
  refine ⟨w, g, e, he, by rw [ev_shader h hj, hf], ?_, ?_⟩
  · simp only [Dispatch.stage]
    rw [ite_eq_right (by omega)]
    simp [List.getElem?_eq_getElem hj', hp]
  · rw [size_graph h, graph_length]; omega

/-- Every event of a trace is an event of the graph. -/
theorem shaderEvent_of_mem (h : ex.events = toGraph (D.graph R)) {w : Fin D.numWg} {g : Fin D.sgPerWg}
    {e : Emit} (he : e ∈ R.trace w g) : ∃ i, D.IsShader R i ∧ ShaderEvent D R ex i w g e := by
  have hm : (Dispatch.renumber (R.trace w g) e, Dispatch.ordinal (R.trace w g) e + 1) ∈ D.staged R := by
    simp only [Dispatch.staged, List.mem_flatMap, List.mem_map]
    exact ⟨w, List.mem_finRange w, g, List.mem_finRange g, e, he, rfl⟩
  obtain ⟨j, hj', hp⟩ := List.getElem_of_mem hm
  have hj : j < (D.shader R).length := by rw [← D.staged_length]; exact hj'
  have hf : (D.shader R)[j] = (D.staged R)[j].1 := by simp [← D.staged_fst R]
  refine ⟨D.pre.length + j, ⟨by omega, by omega⟩, he, by rw [ev_shader h hj, hf, hp], ?_, ?_⟩
  · simp only [Dispatch.stage]
    rw [ite_eq_right (by omega)]
    simp [List.getElem?_eq_getElem hj', hp]
  · rw [size_graph h, graph_length]; omega

/-! ### Host events -/

theorem hostEvents_getElem {ks : List EventKind} {po j : Nat} (hj : j < (D.hostEvents ks po).length) :
    (D.hostEvents ks po)[j] = Emit.mk D.host (po + j) (ks[j]'(by simpa [Dispatch.hostEvents] using hj))
      .device .none false := by
  simp [Dispatch.hostEvents]

/-- Event `i` belongs to the host: its number in the host's program order, and what it is. -/
structure HostEvent (D : Dispatch) (ex : Memory.Exec) (i p : Nat) (k : EventKind) : Prop where
  lt : i < ex.size
  thread : (ex.ev i).thread = D.host
  po : (ex.ev i).poIndex = p
  kind : (ex.ev i).kind = k
  sem : (ex.ev i).memSem = .none
  priv : (ex.ev i).isPriv = false

theorem hostPre (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < D.pre.length) :
    HostEvent D ex i i ((D.hostWrites ++ [.deviceAvail, .deviceVis])[i]'(by
      simpa [Dispatch.pre_length] using hi)) := by
  have hl := graph_length (R := R)
  have he : D.pre[i] = _ := hostEvents_getElem (D := D) (po := 0) hi
  refine ⟨by rw [size_graph h]; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ev_pre h hi, he] <;> simp [asEvent]

theorem hostPost (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < (D.post R.out).length) :
    HostEvent D ex (D.pre.length + (D.shader R).length + i) (D.pre.length + i)
      (([.deviceAvail, .deviceVis] ++ D.cells.map fun (l, w, _) => EventKind.read l w (R.out l) false)[i]'(by
        simpa [post_length] using hi)) := by
  have hl := graph_length (R := R)
  have he : (D.post R.out)[i] = _ := hostEvents_getElem (D := D) (po := D.pre.length) hi
  refine ⟨by rw [size_graph h]; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ev_post h hi, he] <;> simp [asEvent]

/-! ## Accesses, threads and references -/

/-- `i` belongs to the host before the dispatch, to the shader, or to the host after it. -/
theorem event_cases (h : ex.events = toGraph (D.graph R)) {i : Nat} (hi : i < ex.size) :
    i < D.pre.length ∨ D.IsShader R i ∨
      ∃ j, j < (D.post R.out).length ∧ i = D.pre.length + (D.shader R).length + j := by
  rw [size_graph h, graph_length] at hi
  unfold Dispatch.IsShader
  by_cases h1 : i < D.pre.length
  · exact .inl h1
  · by_cases h2 : i < D.pre.length + (D.shader R).length
    · exact .inr (.inl ⟨by omega, h2⟩)
    · exact .inr (.inr ⟨i - (D.pre.length + (D.shader R).length), by omega, by omega⟩)

theorem isAccess_kind {e : MemEvent} (h : e.isAccess = true) :
    (∃ l w v a, e.kind = .read l w v a) ∨ (∃ l w v a, e.kind = .write l w v a) ∨
      ∃ l w v v', e.kind = .rmw l w v v' := by
  unfold MemEvent.isAccess MemEvent.isR MemEvent.isW at h
  cases hk : e.kind <;> simp_all

/-- Accesses to a common byte go through one reference. -/
theorem sref_of_sloc (h : ex.events = toGraph (D.graph R)) (hr : ex.refs = (D.graph R).map Dispatch.refOf)
    {i j : Nat} (hs : ex.sloc i j) : ex.sref i j := by
  have hrw := sloc_rw hs
  have key : ∀ {i}, ex.RW i → ex.refs.getD i 0 =
      (ex.ev i).loc.binding * 2 ^ 32 + (ex.ev i).loc.storageClass.toWord.toNat := by
    intro i hi
    have hlt : i < (D.graph R).length := by rw [← size_graph h]; exact hi.1
    have he := ev_graph h hlt
    have hk : (ex.ev i).kind = (D.graph R)[i].kind := by rw [he]; rfl
    rw [hr]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some, Dispatch.refOf, MemEvent.loc]
    rcases isAccess_kind hi.2 with ⟨l, w, v, a, hx⟩ | ⟨l, w, v, a, hx⟩ | ⟨l, w, v, v', hx⟩ <;>
      rw [← hk, hx]
  obtain ⟨c, h1, h2⟩ := sloc_iff.1 hs
  have e1 := touches_iff.1 h1.2
  have e2 := touches_iff.1 h2.2
  have hq : ex.refs.getD i 0 = ex.refs.getD j 0 := by
    rw [key hrw.1, key hrw.2, ← e1.2.1, ← e1.2.2.1, ← e2.2.1, ← e2.2.2.1]
  exact ⟨hrw.1.1, hrw.2.1, by simp only [Bool.and_eq_true]; exact ⟨⟨hrw.1.2, hrw.2.2⟩, by rw [hq]; exact Nat.beq_refl _⟩⟩

theorem renumber_same (tr : List Emit) (e : Emit) :
    (Dispatch.renumber tr e).thread = e.thread ∧ (Dispatch.renumber tr e).poIndex = e.poIndex ∧
      (Dispatch.renumber tr e).memScope = e.memScope ∧ (Dispatch.renumber tr e).memSem = e.memSem ∧
      (isWgBarrier e.kind = false → (Dispatch.renumber tr e).kind = e.kind) ∧
      (isWgBarrier e.kind = true → (Dispatch.renumber tr e).kind =
        .controlBarrier (Dispatch.ordinal tr e) .workgroup) := by
  unfold Dispatch.renumber
  split
  · rename_i hw; simp [hw]
  · rename_i hw; simp [hw]

namespace ShaderEvent

variable {i : Nat} {w : Fin D.numWg} {g : Fin D.sgPerWg} {e : Emit}

theorem thread (h : ShaderEvent D R ex i w g e) : (ex.ev i).thread = e.thread := by
  rw [h.ev]; exact (renumber_same _ e).1
theorem po (h : ShaderEvent D R ex i w g e) : (ex.ev i).poIndex = e.poIndex := by
  rw [h.ev]; exact (renumber_same _ e).2.1

theorem not_barrier (h : ShaderEvent D R ex i w g e) (ha : (ex.ev i).isAccess = true) :
    isWgBarrier e.kind = false := by
  cases hw : isWgBarrier e.kind
  · rfl
  · have := access_not_cbar ha
    have hk : (ex.ev i).kind = .controlBarrier (Dispatch.ordinal (R.trace w g) e) .workgroup := by
      rw [h.ev]; exact (renumber_same _ e).2.2.2.2.2 hw
    simp [MemEvent.isCBAR, hk] at this

end ShaderEvent

/-! ## Ordering across stages -/

/-- What the theorems below use of a dispatch execution. -/
structure Staged (D : Dispatch) (R : D.Runs) (ex : Memory.Exec) : Prop where
  run : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), ∃ s,
    Simt.Exec SSO (D.env w g) D.prog (D.start w g) (R.trace w g) s
  count : ∀ (w : Fin D.numWg) (g g' : Fin D.sgPerWg) (t t' : Fin D.sgSize), D.active w g t = true →
    D.active w g' t' = true → wgBarriers (R.trace w g) ((D.env w g).tid t) =
      wgBarriers (R.trace w g') ((D.env w g').tid t')
  events : ex.events = toGraph (D.graph R)
  refs : ex.refs = (D.graph R).map Dispatch.refOf
  ssw : ex.ssw = D.ssw R
  consistent : VulkanConsistent ex

theorem _root_.LeanSpv.Vulkan.VulkanDispatchExec.staged {pol : SimtStepPolicy}
    (h : VulkanDispatchExec pol D R ex) : Staged D R ex := by
  obtain ⟨R', h1, h2, h3, -, h'⟩ := vulkanDispatch_sso h
  refine ⟨fun w g => ⟨_, h1 ▸ (h'.run w g).exec⟩, fun w g g' t t' ht ht' => ?_, h.events, h.refs, h.ssw,
    h.consistent⟩
  rw [h.together w g t ht, h.together w g' t' ht', h.aligned w g g']

namespace Staged

variable (h : Staged D R ex)
include h

/-- A shader event is an event of an existing invocation. -/
theorem lane {i : Nat} {w : Fin D.numWg} {g : Fin D.sgPerWg} {e : Emit} (he : ShaderEvent D R ex i w g e) :
    ∃ t : Fin D.sgSize, e.thread = (D.env w g).tid t ∧ D.active w g t = true := by
  obtain ⟨s, hs⟩ := h.run w g
  obtain ⟨t, h1, h2⟩ := (trace_events hs e he.mem).thread
  exact ⟨t, h1, h2⟩

theorem not_host {i : Nat} (hi : D.IsShader R i) : (ex.ev i).thread ≠ D.host := by
  obtain ⟨w, g, e, he⟩ := shaderEvent h.events hi
  obtain ⟨t, ht, -⟩ := h.lane he
  rw [he.thread, ht]
  intro hx
  simp only [Env.tid, Dispatch.env, Dispatch.host, ThreadId.mk.injEq] at hx
  omega

/-- Events of one invocation come from one trace. -/
theorem same_trace {i j : Nat} {w w' : Fin D.numWg} {g g' : Fin D.sgPerWg} {e e' : Emit}
    (he : ShaderEvent D R ex i w g e) (he' : ShaderEvent D R ex j w' g' e')
    (ht : (ex.ev i).thread = (ex.ev j).thread) : w = w' ∧ g = g' := by
  obtain ⟨t, h1, -⟩ := h.lane he
  obtain ⟨t', h2, -⟩ := h.lane he'
  rw [he.thread, he'.thread, h1, h2] at ht
  simp only [Env.tid, Dispatch.env, ThreadId.mk.injEq] at ht
  exact ⟨Fin.ext ht.2.1, Fin.ext ht.2.2.1⟩

omit h in
theorem stage_pre {i : Nat} (hi : i < D.pre.length) : D.stage R i = 0 := by simp [Dispatch.stage, hi]

omit h in
theorem stage_post (j : Nat) :
    D.stage R (D.pre.length + (D.shader R).length + j) = (D.shader R).length + 2 := by
  have : ¬ D.pre.length + (D.shader R).length + j < D.pre.length := by omega
  have hn : (D.staged R)[D.pre.length + (D.shader R).length + j - D.pre.length]? = none := by
    rw [List.getElem?_eq_none]; rw [D.staged_length]; omega
  simp [Dispatch.stage, this, hn]

omit h in
theorem trace_le_shader (w : Fin D.numWg) (g : Fin D.sgPerWg) :
    (R.trace w g).length ≤ (D.shader R).length := by
  have sub : ∀ {α : Type} (l : List α) (f : α → List Emit) (a : α), a ∈ l →
      (f a).length ≤ (l.flatMap f).length := by
    intro α l f a ha
    induction l with
    | nil => cases ha
    | cons b l ih =>
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have := ih ha; omega
  have h1 := sub (List.finRange D.sgPerWg)
    (fun g => (R.trace w g).map (Dispatch.renumber (R.trace w g))) g (List.mem_finRange g)
  have h2 := sub (List.finRange D.numWg) (fun w => (List.finRange D.sgPerWg).flatMap fun g =>
    (R.trace w g).map (Dispatch.renumber (R.trace w g))) w (List.mem_finRange w)
  simp only [List.length_map] at h1
  exact Nat.le_trans h1 h2

theorem stage_shader {i : Nat} (hi : D.IsShader R i) :
    0 < D.stage R i ∧ D.stage R i < (D.shader R).length + 2 := by
  obtain ⟨w, g, e, he⟩ := shaderEvent h.events hi
  rw [he.stage]
  have h1 : Dispatch.ordinal (R.trace w g) e ≤ (R.trace w g).length := List.countP_le_length
  have h2 := trace_le_shader (R := R) w g
  omega

/-- Within an invocation, stages follow program order. -/
theorem stage_mono {i j : Nat} (hp : ex.po i j) : D.stage R i ≤ D.stage R j := by
  have hp' := po_iff.1 hp
  rcases event_cases h.events hp'.1 with hi | hi | ⟨a, ha, rfl⟩
  · rw [stage_pre hi]; exact Nat.zero_le _
  · rcases event_cases h.events hp'.2.1 with hj | hj | ⟨b, hb, rfl⟩
    · exact absurd (hp'.2.2.1.trans (hostPre h.events hj).thread) (h.not_host hi)
    · obtain ⟨w, g, e, he⟩ := shaderEvent h.events hi
      obtain ⟨w', g', e', he'⟩ := shaderEvent h.events hj
      obtain ⟨rfl, rfl⟩ := h.same_trace he he' hp'.2.2.1
      rw [he.stage, he'.stage]
      have := ordinal_mono (tr := R.trace w g) (a := e) (b := e')
        (by rw [← he.thread, ← he'.thread]; exact hp'.2.2.1)
        (by rw [← he.po, ← he'.po]; exact Nat.le_of_lt hp'.2.2.2)
      omega
    · rw [stage_post]; exact Nat.le_of_lt (h.stage_shader hi).2
  · rcases event_cases h.events hp'.2.1 with hj | hj | ⟨b, hb, rfl⟩
    · have h1 := (hostPost h.events ha).po
      have h2 := (hostPre h.events hj).po
      have := hp'.2.2.2
      omega
    · exact absurd (hp'.2.2.1.symm.trans (hostPost h.events ha).thread) (h.not_host hj)
    · rw [stage_post, stage_post]; exact Nat.le_refl _

/-- Every invocation of a workgroup executes a barrier number `k` if some invocation gets past it. -/
theorem barrier_at {i : Nat} {w : Fin D.numWg} {g : Fin D.sgPerWg} {e : Emit}
    (he : ShaderEvent D R ex i w g e) {k : Nat} (hk : k < wgBarriers (R.trace w g) e.thread) :
    ∃ b e', ShaderEvent D R ex b w g e' ∧ e'.thread = e.thread ∧ isWgBarrier e'.kind = true ∧
      Dispatch.ordinal (R.trace w g) e' = k ∧ (ex.ev b).kind = .controlBarrier k .workgroup := by
  obtain ⟨t, ht, -⟩ := h.lane he
  obtain ⟨s, hs⟩ := h.run w g
  rw [ht] at hk
  obtain ⟨e', h1, h2, h3, h4⟩ := barrier_exists hs t hk
  obtain ⟨b, -, hb⟩ := shaderEvent_of_mem h.events h1
  refine ⟨b, e', hb, h2.trans ht.symm, h3, h4, ?_⟩
  rw [hb.ev]
  exact ((renumber_same _ e').2.2.2.2.2 h3).trans (by rw [h4])

/-- A workgroup barrier of the graph has the scope and semantics of one in the program. -/
theorem barrier_instr {b : Nat} {w : Fin D.numWg} {g : Fin D.sgPerWg} {e : Emit}
    (he : ShaderEvent D R ex b w g e) (hw : isWgBarrier e.kind = true) : ∃ bl ∈ D.prog.blocks,
      .controlBarrier .workgroup (ex.ev b).memScope (ex.ev b).memSem ∈ bl.body := by
  obtain ⟨s, hs⟩ := h.run w g
  have hb := (trace_events hs e he.mem).barrier
  have h1 : (ex.ev b).memScope = e.memScope := by rw [he.ev]; exact (renumber_same _ e).2.2.1
  have h2 : (ex.ev b).memSem = e.memSem := by rw [he.ev]; exact (renumber_same _ e).2.2.2.1
  rw [h1, h2]
  unfold isWgBarrier at hw
  split at hw
  · exact hb _ _ (by assumption)
  · cases hw

theorem fullBarrier (hf : allInstrs D.prog Instr.fullBarrier = true) {b : Nat} {w : Fin D.numWg}
    {g : Fin D.sgPerWg} {e : Emit} (he : ShaderEvent D R ex b w g e) (hw : isWgBarrier e.kind = true)
    {c : SemClass} (hc : allInstrs D.prog (Instr.barrierHas c.flag) = true) : FullBarrier ex c b := by
  obtain ⟨bl, h1, h2⟩ := h.barrier_instr he hw
  have h3 := allInstrs_barrier hf h1 h2
  simp only [Instr.fullBarrier, Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨he.lt, ⟨_, by rw [he.ev]; exact (renumber_same _ e).2.2.2.2.2 hw⟩, h3.1.1, h3.1.2, h3.2,
    allInstrs_barrier hc h1 h2⟩

/-- Invocations of one workgroup in increasing stages are on either side of a common barrier. -/
theorem across (hf : allInstrs D.prog Instr.fullBarrier = true) {i j : Nat} (hi : D.IsShader R i)
    (hj : D.IsShader R j) (hai : ex.RW i) (haj : ex.RW j) (hwg : ex.swg i j)
    (ht : (ex.ev i).thread ≠ (ex.ev j).thread) (hlt : D.stage R i < D.stage R j)
    {c : SemClass} (hc : allInstrs D.prog (Instr.barrierHas c.flag) = true) : ∃ b₁ b₂, AcrossBarrier ex c i b₁ b₂ j := by
  have hwf := h.consistent.wf
  obtain ⟨w, g, e, he⟩ := shaderEvent h.events hi
  obtain ⟨w', g', e', he'⟩ := shaderEvent h.events hj
  obtain ⟨t, h1, a1⟩ := h.lane he
  obtain ⟨t', h2, a2⟩ := h.lane he'
  obtain rfl : w = w' := by
    have := (swg_iff.1 hwg).2.2
    rw [he.thread, he'.thread, h1, h2] at this
    exact Fin.ext this.2
  rw [he.stage, he'.stage] at hlt
  have hk' : Dispatch.ordinal (R.trace w g) e < wgBarriers (R.trace w g') e'.thread :=
    Nat.lt_of_lt_of_le (by omega) (ordinal_le e')
  have hk : Dispatch.ordinal (R.trace w g) e < wgBarriers (R.trace w g) e.thread := by
    rw [h1, h.count w g g' t t' a1 a2, ← h2]; exact hk'
  obtain ⟨b₁, x₁, B₁, T₁, W₁, O₁, K₁⟩ := h.barrier_at he hk
  obtain ⟨b₂, x₂, B₂, T₂, W₂, O₂, K₂⟩ := h.barrier_at he' hk'
  have s1 : ex.sthd i b₁ := sthd_iff.2 ⟨hai.1, B₁.lt, by rw [he.thread, B₁.thread, T₁]⟩
  have s2 : ex.sthd b₂ j := sthd_iff.2 ⟨B₂.lt, haj.1, by rw [he'.thread, B₂.thread, T₂]⟩
  refine ⟨b₁, b₂, h.fullBarrier hf B₁ W₁ hc, h.fullBarrier hf B₂ W₂ hc, ⟨B₁.lt, B₂.lt, ?_⟩, ?_, ?_, ht⟩
  · have hw : ex.swg b₁ b₂ := swg_trans (swg_symm (sthd_swg s1)) (swg_trans hwg (swg_symm (sthd_swg s2)))
    simp only [sameBarrier, cbarKey, K₁, K₂, Bool.and_eq_true, beq_self_eq_true, and_true]
    exact ⟨Nat.beq_refl _, hw.2.2⟩
  · have hne : i ≠ b₁ := by
      rintro rfl
      have := access_not_cbar hai.2
      simp [MemEvent.isCBAR, K₁] at this
    rcases po_total hwf s1 hne with hp | hp
    · exact hp
    · have := ordinal_lt B₁.mem W₁ (b := e) T₁ (by rw [← B₁.po, ← he.po]; exact (po_iff.1 hp).2.2.2)
      omega
  · have hne : b₂ ≠ j := by
      rintro rfl
      have := access_not_cbar haj.2
      simp [MemEvent.isCBAR, K₂] at this
    rcases po_total hwf s2 hne with hp | hp
    · exact hp
    · have := ordinal_mono (tr := R.trace w g') (a := e') (b := x₂) T₂.symm
        (by rw [← B₂.po, ← he'.po]; exact Nat.le_of_lt (po_iff.1 hp).2.2.2)
      omega

/-! ### The host -/

theorem sysSync_iff {i j : Nat} : ex.sysSync i j ↔ i < ex.size ∧ j < ex.size ∧ (i, j) ∈ D.ssw R := by
  simp only [sysSync, prel, h.ssw, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨h1, h2, ⟨a, b⟩, h3, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, _, h3, rfl, rfl⟩

theorem ssw_hb {i j : Nat} (hi : i < ex.size) (hj : j < ex.size) (hs : (i, j) ∈ D.ssw R) : ex.hb i j :=
  ithb_hb (M := [.uniform]) (by simp) (.single (.inl (.inl (.inl (h.sysSync_iff.2 ⟨hi, hj, hs⟩)))))

omit h in
theorem mem_ssw {i : Nat} (hi : D.IsShader R i) : (D.pre.length - 2, i) ∈ D.ssw R ∧
    (D.pre.length - 1, i) ∈ D.ssw R ∧ (i, D.pre.length + (D.shader R).length) ∈ D.ssw R := by
  obtain ⟨h1, h2⟩ := hi
  have hr : i - D.pre.length ∈ List.range (D.shader R).length := List.mem_range.2 (by omega)
  have he : D.pre.length + (i - D.pre.length) = i := by omega
  refine ⟨?_, ?_, ?_⟩ <;> refine List.mem_flatMap.2 ⟨_, hr, ?_⟩ <;> simp [he]

omit h in
theorem host_po {i j p q : Nat} {k k' : EventKind} (hi : HostEvent D ex i p k) (hj : HostEvent D ex j q k')
    (hpq : p < q) : ex.po i j :=
  po_iff.2 ⟨hi.lt, hj.lt, hi.thread.trans hj.thread.symm, by rw [hi.po, hj.po]; exact hpq⟩

/-- A host write before the dispatch is location-ordered before the shader's accesses. -/
theorem pre_locord {i j : Nat} (hi : i < D.pre.length) (hj : D.IsShader R j) (hs : ex.sloc i j)
    (hW : ex.W i) : ex.locord i j := by
  have hrw := sloc_rw hs
  have hl := D.pre_length
  have h0 := hostPre h.events (R := R) hi
  -- the availability and the visibility operation
  have ha := hostPre h.events (R := R) (i := D.pre.length - 2) (by omega)
  have hv := hostPre h.events (R := R) (i := D.pre.length - 1) (by omega)
  rw [List.getElem_append_right (by omega)] at ha hv
  simp only [show D.pre.length - 2 - D.hostWrites.length = 0 by omega, List.getElem_cons_zero] at ha
  simp only [show D.pre.length - 1 - D.hostWrites.length = 1 by omega, List.getElem_cons_succ,
    List.getElem_cons_zero] at hv
  have hlt : i < D.pre.length - 2 := by
    apply Classical.byContradiction; intro hn
    have hk := h0.kind
    rw [List.getElem_append_right (by omega)] at hk
    have hW' := hW.2
    rcases (by omega : i = D.pre.length - 2 ∨ i = D.pre.length - 1) with rfl | rfl
    · simp [MemEvent.isW, ha.kind] at hW'
    · simp [MemEvent.isW, hv.kind] at hW'
  have hA : ex.AVDEVICE (D.pre.length - 2) := ⟨ha.lt, by simp [MemEvent.isAVDEVICE, ha.kind]⟩
  have hV : ex.VISDEVICE (D.pre.length - 1) := ⟨hv.lt, by simp [MemEvent.isVISDEVICE, hv.kind]⟩
  have p1 : ex.hb i (D.pre.length - 2) := po_hb (host_po h0 ha hlt)
  have p2 : ex.hb (D.pre.length - 2) (D.pre.length - 1) := po_hb (host_po ha hv (by omega))
  have m := mem_ssw hj
  have i1 : ex.avvisinc i (D.pre.length - 2) := .inl (.inl (.inl (.inl ⟨hrw.1, hA⟩)))
  have i2 : ex.avvisinc (D.pre.length - 1) j := .inl (.inl (.inl (.inr ⟨hV, hrw.2⟩)))
  refine ⟨hs, ?_⟩
  by_cases hR : ex.R j
  · exact .inr ⟨i, ⟨rfl, hW⟩, _, ⟨p1, i1⟩, _, ⟨rfl, hA⟩, _, p2, _, ⟨rfl, hV⟩, j,
      ⟨h.ssw_hb hv.lt hrw.2.1 m.2.1, i2⟩, rfl, hR⟩
  · have hWj : ex.W j := ⟨hrw.2.1, by
      have := hrw.2.2
      simp only [MemEvent.isAccess, Bool.or_eq_true] at this
      exact this.resolve_left fun hr => hR ⟨hrw.2.1, hr⟩⟩
    exact .inl (.inr ⟨i, ⟨rfl, hW⟩, _, ⟨p1, i1⟩, _, ⟨rfl, hA⟩, j, h.ssw_hb ha.lt hrw.2.1 m.1, rfl, hWj⟩)

/-- A write of the shader is location-ordered before the host's reads after the dispatch. -/
theorem post_locord {i j : Nat} (hi : D.IsShader R i) (hj : j < (D.post R.out).length)
    (hs : ex.sloc i (D.pre.length + (D.shader R).length + j)) (hW : ex.W i) :
    ex.locord i (D.pre.length + (D.shader R).length + j) := by
  have hrw := sloc_rw hs
  have hl := post_length (R := R)
  have h0 := hostPost h.events hj
  have ha := hostPost h.events (R := R) (i := 0) (by omega)
  have hv := hostPost h.events (R := R) (i := 1) (by omega)
  simp only [List.cons_append, List.getElem_cons_zero, Nat.add_zero] at ha
  simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at hv
  have h2 : 2 ≤ j := by
    apply Classical.byContradiction; intro hn
    have hR' := hrw.2.2
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [MemEvent.isAccess, MemEvent.isR, MemEvent.isW, ha.kind] at hR'
    · simp [MemEvent.isAccess, MemEvent.isR, MemEvent.isW, hv.kind] at hR'
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hR : ex.R (D.pre.length + (D.shader R).length + (j + 2)) := by
    refine ⟨h0.lt, ?_⟩
    have hk := h0.kind
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map] at hk
    simp [MemEvent.isR, hk]
  have hA : ex.AVDEVICE (D.pre.length + (D.shader R).length) := ⟨ha.lt, by simp [MemEvent.isAVDEVICE, ha.kind]⟩
  have hV : ex.VISDEVICE (D.pre.length + (D.shader R).length + 1) :=
    ⟨hv.lt, by simp [MemEvent.isVISDEVICE, hv.kind]⟩
  exact ⟨hs, .inr ⟨i, ⟨rfl, hW⟩, _, ⟨h.ssw_hb hrw.1.1 ha.lt (mem_ssw hi).2.2,
      .inl (.inl (.inl (.inl ⟨hrw.1, hA⟩)))⟩, _, ⟨rfl, hA⟩, _, po_hb (host_po ha hv (by omega)), _, ⟨rfl, hV⟩,
    _, ⟨po_hb (host_po hv h0 (by omega)), .inl (.inl (.inl (.inr ⟨hV, hrw.2⟩)))⟩, rfl, hR⟩⟩

end Staged

/-! ## The theorem -/

/-- How the kernel uses shared memory, as seen in one execution. -/
structure EpochDisjoint (D : Dispatch) (R : D.Runs) (ex : Memory.Exec) : Prop where
  /-- Conflicting accesses of different invocations are non-private, and to memory of a class that the
  semantics of every workgroup barrier include (`UniformMemory` for buffers, `WorkgroupMemory`). -/
  shared : ∀ i j, D.IsShader R i → D.IsShader R j → ex.sloc i j → ex.W i ∨ ex.W j →
    (ex.ev i).thread ≠ (ex.ev j).thread →
    ex.NONPRIV i ∧ ∃ c, ex.SC [c] i ∧ allInstrs D.prog (Instr.barrierHas c.flag) = true
  /-- If an invocation writes a byte that another one accesses, they are in the same workgroup, in different
  epochs. -/
  disjoint : ∀ i j, D.IsShader R i → D.IsShader R j → ex.W i → ex.sloc i j →
    (ex.ev i).thread ≠ (ex.ev j).thread → ex.swg i j ∧ D.stage R i ≠ D.stage R j
  /-- Writes are made available by themselves (`coherent`), or by every workgroup barrier. -/
  avail : (∀ i, D.IsShader R i → ex.W i → ex.NONPRIV i → ex.AVWG i) ∨
    allInstrs D.prog (Instr.barrierHas .makeAvailable) = true
  /-- Reads are made visible by themselves, or by every workgroup barrier. -/
  visible : (∀ i, D.IsShader R i → ex.R i → ex.NONPRIV i → ex.VISWG i) ∨
    allInstrs D.prog (Instr.barrierHas .makeVisible) = true

namespace Staged

variable (h : Staged D R ex) (hf : allInstrs D.prog Instr.fullBarrier = true) (hd : EpochDisjoint D R ex)
include h hf hd

theorem shader_locord {i j : Nat} (hi : D.IsShader R i) (hj : D.IsShader R j) (hs : ex.sloc i j)
    (hcf : ex.W i ∨ ex.W j)
    (hwg : ex.swg i j) (ht : (ex.ev i).thread ≠ (ex.ev j).thread) (hlt : D.stage R i < D.stage R j) :
    ex.locord i j := by
  have hrw := sloc_rw hs
  obtain ⟨hni, c, hsi, hc⟩ := hd.shared i j hi hj hs hcf ht
  obtain ⟨hnj, -⟩ := hd.shared j i hj hi (sloc_symm hs) hcf.symm (Ne.symm ht)
  have hsj : ex.SC [c] j := by
    obtain ⟨x, h1, h2⟩ := sloc_iff.1 hs
    have e1 := (touches_iff.1 h1.2).2.1
    have e2 := (touches_iff.1 h2.2).2.1
    refine ⟨hrw.2.1, ?_⟩
    have := hsi.2
    simp only [MemEvent.semClass?, ← e1, Bool.and_eq_true] at this
    simp only [MemEvent.semClass?, ← e2, Bool.and_eq_true]
    exact ⟨hrw.2.2, this.2⟩
  obtain ⟨b₁, b₂, hab⟩ := h.across hf hi hj hrw.1 hrw.2 hwg ht hlt hc
  -- availability and visibility operations of the barriers
  have has : ∀ {b : Nat} {f : MemSemMask}, allInstrs D.prog (Instr.barrierHas f) = true →
      FullBarrier ex c b → (ex.ev b).memSem.has f = true := by
    intro b f hp hb
    obtain ⟨d, hk⟩ := hb.kind
    have hsh : D.IsShader R b := by
      rcases event_cases h.events hb.lt with hx | hx | ⟨x, hx, rfl⟩
      · have := (hostPre h.events (R := R) hx).sem
        have hacq := hb.acq
        rw [this] at hacq; exact absurd hacq (by decide)
      · exact hx
      · have := (hostPost h.events hx).sem
        have hacq := hb.acq
        rw [this] at hacq; exact absurd hacq (by decide)
    obtain ⟨w, g, e, he⟩ := shaderEvent h.events hsh
    have hw : isWgBarrier e.kind = true := by
      cases hw : isWgBarrier e.kind
      · have h1 : (ex.ev b).kind = e.kind := by rw [he.ev]; exact (renumber_same _ e).2.2.2.2.1 hw
        rw [← h1, hk] at hw; cases hw
      · rfl
    obtain ⟨bl, h1, h2⟩ := h.barrier_instr he hw
    exact allInstrs_barrier hp h1 h2
  refine controlBarrier_locord hab hsi hsj hni hnj hs (sref_of_sloc h.events h.refs hs) (fun hW => ?_)
    (fun hR => ?_)
  · rcases hd.avail with ha | ha
    · exact .inl (ha i hi hW hni)
    · refine .inr ⟨hab.first.lt, ?_⟩
      have := hab.first.isREL.2
      simp only [MemEvent.isSEMAV, Bool.and_eq_true]
      exact ⟨this, has ha hab.first⟩
  · rcases hd.visible with ha | ha
    · exact .inl (ha j hj hR hnj)
    · refine .inr ⟨hab.second.lt, ?_⟩
      have := hab.second.isACQ.2
      simp only [MemEvent.isSEMVIS, Bool.and_eq_true]
      exact ⟨this, has ha hab.second⟩

/-- **Conflicting accesses in increasing stages are location-ordered.** -/
theorem locord_of_stage {i j : Nat} (hs : ex.sloc i j) (hc : ex.W i ∨ ex.W j)
    (hlt : D.stage R i < D.stage R j) : ex.locord i j := by
  have hrw := sloc_rw hs
  have hr := sref_of_sloc h.events h.refs hs
  by_cases ht : (ex.ev i).thread = (ex.ev j).thread
  · have hne : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ hlt
    rcases po_total h.consistent.wf (sthd_iff.2 ⟨hrw.1.1, hrw.2.1, ht⟩) hne with hp | hp
    · exact locord_sameThread hs hr hp
    · exact absurd (h.stage_mono hp) (by omega)
  have write_or : ∀ {k}, ex.RW k → ¬ ex.R k → ex.W k := by
    intro k hk hn
    refine ⟨hk.1, ?_⟩
    have := hk.2
    simp only [MemEvent.isAccess, Bool.or_eq_true] at this
    exact this.resolve_left fun hx => hn ⟨hk.1, hx⟩
  rcases event_cases h.events hrw.1.1 with hi | hi | ⟨a, ha, rfl⟩
  · -- the host's accesses before the dispatch are writes
    have hWi : ex.W i := by
      refine write_or hrw.1 fun hR => ?_
      have hk := (hostPre h.events (R := R) hi).kind
      have hm := List.getElem_mem (l := D.hostWrites ++ [.deviceAvail, .deviceVis]) (n := i)
        (by simpa [Dispatch.pre_length] using hi)
      rw [← hk] at hm
      have hR' := hR.2
      simp only [List.mem_append, Dispatch.hostWrites, List.mem_filterMap, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with ⟨⟨l, w, c⟩, -, hm⟩ | hm | hm
      · cases c with
        | none => simp at hm
        | some v => simp only [Option.map_some, Option.some.injEq] at hm; simp [MemEvent.isR, ← hm] at hR'
      · simp [MemEvent.isR, hm] at hR'
      · simp [MemEvent.isR, hm] at hR'
    rcases event_cases h.events hrw.2.1 with hj | hj | ⟨b, hb, rfl⟩
    · exact absurd ((hostPre h.events (R := R) hi).thread.trans (hostPre h.events (R := R) hj).thread.symm) ht
    · exact h.pre_locord hi hj hs hWi
    · exact absurd ((hostPre h.events (R := R) hi).thread.trans (hostPost h.events hb).thread.symm) ht
  · rcases event_cases h.events hrw.2.1 with hj | hj | ⟨b, hb, rfl⟩
    · rw [stage_pre hj] at hlt; omega
    · have hwg : ex.swg i j := by
        rcases hc with hc | hc
        · exact (hd.disjoint i j hi hj hc hs ht).1
        · exact swg_symm (hd.disjoint j i hj hi hc (sloc_symm hs) (Ne.symm ht)).1
      exact h.shader_locord hf hd hi hj hs hc hwg ht hlt
    · refine h.post_locord hi hb hs (hc.resolve_right fun hx => ?_)
      have hk := (hostPost h.events hb).kind
      have hm := List.getElem_mem (l := [.deviceAvail, .deviceVis] ++
        D.cells.map fun (l, w, _) => EventKind.read l w (R.out l) false) (n := b)
        (by simpa [post_length] using hb)
      rw [← hk] at hm
      have hx' := hx.2
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
      rcases hm with (hm | hm) | ⟨⟨l, w, c⟩, -, hm⟩
      · simp [MemEvent.isW, hm] at hx'
      · simp [MemEvent.isW, hm] at hx'
      · simp [MemEvent.isW, ← hm] at hx'
  · rcases event_cases h.events hrw.2.1 with hj | hj | ⟨b, hb, rfl⟩
    · rw [stage_pre hj] at hlt; omega
    · have := (h.stage_shader hj).2
      rw [stage_post] at hlt; omega
    · rw [stage_post, stage_post] at hlt; omega

theorem raceFree : VulkanRaceFree ex := by
  rintro i j ⟨hs, ⟨⟨hconf, -⟩, hne⟩, hnl⟩
  have hrw := sloc_rw hs
  have hr := sref_of_sloc h.events h.refs hs
  apply hnl
  have hc : ex.W i ∨ ex.W j := by
    rcases hconf with (⟨hW, _⟩ | ⟨hW, _⟩) | ⟨_, hW⟩
    · exact .inl hW
    · exact .inl hW
    · exact .inr hW
  by_cases ht : (ex.ev i).thread = (ex.ev j).thread
  · rcases po_total h.consistent.wf (sthd_iff.2 ⟨hrw.1.1, hrw.2.1, ht⟩) hne with hp | hp
    · exact .inl (locord_sameThread hs hr hp)
    · exact .inr (locord_sameThread (sloc_symm hs) (sref_symm hr) hp)
  rcases Nat.lt_trichotomy (D.stage R i) (D.stage R j) with hx | hx | hx
  · exact .inl (h.locord_of_stage hf hd hs hc hx)
  · exfalso
    -- conflicting accesses of one stage are in one thread
    rcases event_cases h.events hrw.1.1 with hi | hi | ⟨a, ha, rfl⟩
    · rcases event_cases h.events hrw.2.1 with hj | hj | ⟨b, hb, rfl⟩
      · exact ht ((hostPre h.events (R := R) hi).thread.trans (hostPre h.events (R := R) hj).thread.symm)
      · have := (h.stage_shader hj).1; rw [stage_pre hi] at hx; omega
      · exact ht ((hostPre h.events (R := R) hi).thread.trans (hostPost h.events hb).thread.symm)
    · rcases event_cases h.events hrw.2.1 with hj | hj | ⟨b, hb, rfl⟩
      · have := (h.stage_shader hi).1; rw [stage_pre hj] at hx; omega
      · rcases hc with hc | hc
        · exact (hd.disjoint i j hi hj hc hs ht).2 hx
        · exact (hd.disjoint j i hj hi hc (sloc_symm hs) (Ne.symm ht)).2 hx.symm
      · have := (h.stage_shader hi).2; rw [stage_post] at hx; omega
    · rcases event_cases h.events hrw.2.1 with hj | hj | ⟨b, hb, rfl⟩
      · exact ht ((hostPost h.events ha).thread.trans (hostPre h.events (R := R) hj).thread.symm)
      · have := (h.stage_shader hj).2; rw [stage_post] at hx; omega
      · exact ht ((hostPost h.events ha).thread.trans (hostPost h.events hb).thread.symm)
  · exact .inr (h.locord_of_stage hf hd (sloc_symm hs) hc.symm hx)

/-- The read `r` takes byte `c` from `w`, if `w` is the last write to it in its stage and no write comes
between the two. -/
theorem read_source {c : Cell} {w r : Nat} (hW : ex.W w) (hR : ex.R r) (htw : ex.touch c w)
    (htr : ex.touch c r) (hlt : D.stage R w < D.stage R r)
    (hlast : ∀ w', ex.W w' → ex.touch c w' → D.stage R w' = D.stage R w → w' ≠ w → ex.po w' w)
    (hnone : ∀ w', ex.W w' → ex.touch c w' → D.stage R w < D.stage R w' →
      D.stage R r < D.stage R w' ∨ ex.po r w') : ex.rfAt c w r := by
  have lo : ∀ {i j}, ex.touch c i → ex.touch c j → ex.W i ∨ ex.W j → D.stage R i < D.stage R j →
      ex.locord i j := fun hi hj => h.locord_of_stage hf hd (sloc_iff.2 ⟨c, hi, hj⟩)
  have lp : ∀ {i j}, ex.touch c i → ex.touch c j → ex.po i j → ex.locord i j := fun hi hj =>
    have hs := sloc_iff.2 ⟨c, hi, hj⟩
    locord_sameThread hs (sref_of_sloc h.events h.refs hs)
  refine read_from_last_write h.consistent hW hR htw htr (lo htw htr (.inl hW) hlt) fun w' hw' ht' hne => ?_
  rcases Nat.lt_trichotomy (D.stage R w') (D.stage R w) with hx | hx | hx
  · exact .inl (lo ht' htw (.inl hw') hx)
  · exact .inl (lp ht' htw (hlast w' hw' ht' hx hne))
  · rcases hnone w' hw' ht' hx with hx' | hx'
    · exact .inr (lo htr ht' (.inr hw') hx')
    · exact .inr (lp htr ht' hx')

end Staged

/-- **Barrier epochs give race freedom and determinism.** Let every workgroup barrier of the program be
`OpControlBarrier(Workgroup, Workgroup, AcquireRelease | c | …)` for the storage classes `c` that
invocations share, with availability and visibility on the barriers or on the accesses, and let no two
invocations conflict on a byte within an epoch, nor in different workgroups. Then in every consistent execution, under every subgroup
model, there is no data race, and a read returns the value of the last write of an earlier epoch: of the
host before the dispatch, of any invocation before a barrier, and, for the host's reads after the
dispatch, of any invocation at all. -/
theorem epoch_disjoint_dispatch_raceFree_and_deterministic {pol : SimtStepPolicy} {D : Dispatch}
    {R : D.Runs} {ex : Memory.Exec} (he : VulkanDispatchExec pol D R ex)
    (hf : allInstrs D.prog Instr.fullBarrier = true) (hd : EpochDisjoint D R ex) :
    VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
    ∀ w r, ex.W w → ex.R r → (ex.ev w).sameFootprint (ex.ev r) = true → D.stage R w < D.stage R r →
      (∀ w', ex.W w' → ex.sloc w' w → D.stage R w' = D.stage R w → w' ≠ w → ex.po w' w) →
      (∀ w', ex.W w' → ex.sloc w' w → D.stage R w < D.stage R w' →
        D.stage R r < D.stage R w' ∨ ex.po r w') →
      (ex.ev r).readVal = (ex.ev w).writtenVal := by
  have h := he.staged
  have hrf := h.raceFree hf hd
  refine ⟨hrf, (raceFree_iff_not_hasDataRace ex).1 hrf, fun w r hW hR hfp hlt hlast hnone => ?_⟩
  refine readVal_eq h.consistent.wf hR hW hfp fun c htr => ?_
  have htw : ex.touch c w := ⟨hW.1, (touches_congr hfp c).trans htr.2⟩
  exact h.read_source hf hd hW hR htw htr hlt
    (fun w' h1 h2 => hlast w' h1 (sloc_iff.2 ⟨c, h2, htw⟩))
    (fun w' h1 h2 => hnone w' h1 (sloc_iff.2 ⟨c, h2, htw⟩))

end

#leanspv_verify_axioms epoch_disjoint_dispatch_raceFree_and_deterministic

end LeanSpv.Vulkan
