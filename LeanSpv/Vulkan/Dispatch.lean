import LeanSpv.Simt.Hierarchy
import LeanSpv.Memory.DrfTheorems

/-!
# Whole compute dispatches (`LeanSpv.Vulkan.Dispatch`)

`VulkanDispatchExec pol D R ex`: the event graph `ex` is a consistent execution of the dispatch `D`, in
which every subgroup of every workgroup runs `D.prog` under the SIMT-Step policy `pol`.

The operational and the axiomatic half meet as follows. Each subgroup is a `Simt.Exec` in
`MemMode.free`: its loads return arbitrary values. The events of all subgroups form one
`Memory.Exec` together with those of the host, and `VulkanConsistent` accepts it only if every value read
has a source (`read_justified`).

**Barriers.** `SiteExec` records the dynamic instance (dynamic block and program counter) of each workgroup
barrier a subgroup executes. All subgroups of a workgroup must have executed the same instances, with all
of their lanes; the `k`-th gets the instance number `k`, so that its events pair up in `scbarinst` across
subgroups.

**Host.** The host writes the initial contents of the descriptors, then device-domain availability and
visibility operations synchronize with every shader event, as queue submission does. After the dispatch the
same happens in the other direction and the host reads all descriptors back. `Workgroup` memory has no
initial contents: a read before any write returns whatever `Memory.Exec.init` holds, which is arbitrary.
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory

/-! ## Subgroup executions with their barrier instances -/

section
variable {n : Nat}

/-- The dynamic instance of the workgroup barrier a choice executes, if it does. -/
def wgSite (prog : Prog) (s : State n) : Choice n → List (Dyn × Nat)
  | .group t => match siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc with
    | some (.instr _ (.controlBarrier .workgroup _ _)) =>
      [((s.core.threads t).dyn, (s.core.threads t).pc)]
    | _ => []
  | _ => []

/-- `Simt.Exec` with the dynamic instances of the workgroup barriers, in order. -/
inductive SiteExec (pol : SimtStepPolicy) (env : Env) (prog : Prog) (s : State n) :
    List Emit → List (Dyn × Nat) → State n → Prop where
  | nil : SiteExec pol env prog s [] [] s
  | snoc {tr ev : List Emit} {sites : List (Dyn × Nat)} {s' s'' : State n} (c : Choice n) :
      SiteExec pol env prog s tr sites s' → step pol env prog s' c = some (s'', ev) →
      SiteExec pol env prog s (tr ++ ev) (sites ++ wgSite prog s' c) s''

variable {pol : SimtStepPolicy} {env : Env} {prog : Prog}

theorem SiteExec.exec {s s' : State n} {tr : List Emit} {sites : List (Dyn × Nat)}
    (h : SiteExec pol env prog s tr sites s') : Simt.Exec pol env prog s tr s' := by
  induction h with
  | nil => exact .nil
  | snoc c _ hs ih => exact .snoc c ih hs

theorem SiteExec.trans {s s' s'' : State n} {tr tr' : List Emit} {σ σ' : List (Dyn × Nat)}
    (h : SiteExec pol env prog s tr σ s') (h' : SiteExec pol env prog s' tr' σ' s'') :
    SiteExec pol env prog s (tr ++ tr') (σ ++ σ') s'' := by
  induction h' with
  | nil => simpa using h
  | snoc c _ hs ih => rw [← List.append_assoc, ← List.append_assoc]; exact .snoc c ih hs

/-- Is it a control barrier of execution scope `Workgroup`? -/
def isWgBarrier : EventKind → Bool
  | .controlBarrier _ .workgroup => true
  | _ => false

theorem execInstr_kind {mode : MemMode} {rv : BitVec 64} {th : Thread} {mem : Mem} {i : Instr}
    {r : Thread × Mem × Option Proto} (h : execInstr mode rv th mem i = .ok r) :
    ∀ p, r.2.2 = some p → ∀ d s, p.1 ≠ .controlBarrier d s := by
  intro p hp d s
  cases i <;> simp only [execInstr, Res.bind_eq_ok] at h
  case atomicCompareExchange =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; simp only at hp; split at hp
      · cases hp
      · cases hp; simp
    · cases h; simp only [readEvent] at hp; split at hp
      · cases hp
      · cases hp; simp
  case compositeExtract =>
    obtain ⟨v, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; cases hp
    · cases h
  case «variable» => split at h <;> cases h; cases hp
  case load =>
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    cases h; simp only [readEvent] at hp; split at hp <;> cases hp; simp
  case store =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
    cases h; simp only [writeEvent] at hp; split at hp <;> cases hp; simp
  case atomicRmw =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    cases h; simp only at hp; split at hp <;> cases hp; simp
  all_goals first
    | (cases h; done)
    | (cases h; cases hp; done)
    | (cases h; cases hp; simp; done)
    | (obtain ⟨_, -, h⟩ := h; cases h; cases hp; done)
    | (obtain ⟨_, -, _, -, h⟩ := h; cases h; cases hp; done)
    | (obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; cases hp; done)
    | (obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases h; cases hp; done)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; cases hp; done)

theorem laneExec_kind {mode : MemMode} {rv : BitVec 64} {th : Thread} {mem : Mem}
    {r : Thread × Mem × Option Proto} (h : laneExec prog mode rv th mem = .ok r) :
    ∀ p, r.2.2 = some p → ∀ d s, p.1 ≠ .controlBarrier d s := by
  unfold laneExec at h
  split at h
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h; intro p hp; cases hp
  · exact execInstr_kind h
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h; intro p hp; cases hp
  · cases h

/-- Lane steps emit no control barriers. -/
theorem laneStep_kind (t : Fin n) (rv : BitVec 64) (c : Core n) :
    ∀ e ∈ (laneStep env prog t rv c).2, isWgBarrier e.kind = false := by
  unfold laneStep
  split
  · simp
  · simp
  · rename_i hx
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    have := laneExec_kind hx _ rfl
    simp only
    unfold isWgBarrier
    split
    · exact absurd rfl (this _ _)
    · rfl

theorem runLanes_kind : ∀ (o : List (Fin n × BitVec 64)) (c : Core n),
    ∀ e ∈ (runLanes env prog o c).2, isWgBarrier e.kind = false
  | [], _ => by simp [runLanes]
  | (t, rv) :: o, c => by
    unfold runLanes
    split
    · simp
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact laneStep_kind t rv c e he
      · exact runLanes_kind o _ e he

/-- A step that executes a workgroup barrier emits one of its events. -/
theorem wgSite_emits {s s' : State n} {ev : List Emit} {c : Choice n}
    (h : step pol env prog s c = some (s', ev)) (hs : wgSite prog s c ≠ []) :
    ∃ e ∈ ev, isWgBarrier e.kind = true := by
  cases c with
  | lane | arrive | collective => exact absurd rfl hs
  | group t =>
    simp only [wgSite] at hs
    simp only [step] at h
    split at h
    · rename_i hen
      simp only [Bool.and_eq_true] at hen
      split at hs
      · rename_i b m sem hsite
        rw [hsite] at h
        simp only [Instr.cls, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨_, List.mem_map.mpr ⟨t, mem_lanes.mpr ?_, rfl⟩, rfl⟩
        simp [Core.atSite, hen.1.2]
      · exact absurd rfl hs
    · cases h

/-- An execution that emits no workgroup barrier executes none. -/
theorem SiteExec.of_exec {s s' : State n} {tr : List Emit} (h : Simt.Exec pol env prog s tr s')
    (hk : ∀ e ∈ tr, isWgBarrier e.kind = false) : SiteExec pol env prog s tr [] s' := by
  induction h with
  | nil => exact .nil
  | @snoc tr ev s' s'' c _ hs ih =>
    have h0 : wgSite prog s' c = [] := Classical.byContradiction fun hne => by
      obtain ⟨e, he, hw⟩ := wgSite_emits hs hne
      rw [hk e (List.mem_append.mpr (.inr he))] at hw; cases hw
    have := SiteExec.snoc c (ih fun e he => hk e (List.mem_append.mpr (.inl he))) hs
    rwa [h0] at this

/-- `exec_mono` for executions with barrier instances. -/
theorem SiteExec.mono {p q : SimtStepPolicy} (h : p.weakensTo q = true) {s s' : State n}
    {tr : List Emit} {σ : List (Dyn × Nat)} (he : SiteExec p env prog s tr σ s') :
    ∃ s₂, SiteExec q env prog s tr σ s₂ ∧ s₂.core = s'.core := by
  suffices ∃ s₂, SiteExec q env prog s tr σ s₂ ∧ Sim q prog s' s₂ from
    let ⟨s₂, h1, h2⟩ := this; ⟨s₂, h1, h2.core⟩
  induction he with
  | nil => exact ⟨s, .nil, rfl, fun _ hx _ => hx⟩
  | @snoc tr ev σ s' s'' c _ hs ih =>
    obtain ⟨s₂, h1, hsim⟩ := ih
    by_cases hc : ∃ t, c = .group t
    · obtain ⟨t, rfl⟩ := hc
      have hcore := hsim.core
      refine ⟨{ s₂ with core := s''.core }, ?_, ?_⟩
      · have hst : step q env prog s₂ (.group t) = some ({ s₂ with core := s''.core }, ev) := by
          simp only [step, hcore] at hs ⊢
          split at hs
          · split at hs
            · split at hs
              · rename_i h1 _ _ _ _ h3
                cases hs
                simp only [h1, h3, ite_true]
              · cases hs
            · cases hs
          · cases hs
        have hw : wgSite prog s₂ (.group t) = wgSite prog s' (.group t) := by simp only [wgSite, hcore]
        exact hw ▸ h1.snoc _ hst
      · refine ⟨rfl, fun x hx hm => ?_⟩
        have : s''.synced = s'.synced := by
          simp only [step] at hs
          split at hs
          · split at hs
            · split at hs
              · cases hs; rfl
              · cases hs
            · cases hs
          · cases hs
        exact hsim.synced x (this ▸ hx) hm
    · obtain ⟨s₃, h3, hsim'⟩ := step_sim h hs hsim
      have hk : ∀ e ∈ ev, isWgBarrier e.kind = false := by
        cases c with
        | group t => exact absurd ⟨t, rfl⟩ hc
        | arrive t =>
          simp only [step] at hs
          split at hs
          · cases hs; simp
          · cases hs
        | lane t rv =>
          simp only [step] at hs
          split at hs
          · cases hs; exact laneStep_kind t rv _
          · cases hs
        | collective t o =>
          simp only [step] at hs
          split at hs
          · cases hs; exact runLanes_kind o _
          · cases hs
      have h0 : wgSite prog s' c = [] := by
        cases c with
        | group t => exact absurd ⟨t, rfl⟩ hc
        | _ => rfl
      rw [h0]
      exact ⟨s₃, h1.trans (.of_exec h3 hk), hsim'⟩

end

/-! ## Dispatches -/

/-- A compute dispatch: workgroups × subgroups × lanes, the registers each lane starts with, and the
initial contents and extent of shared memory. -/
structure Dispatch where
  prog    : Prog
  numWg   : Nat
  sgPerWg : Nat
  sgSize  : Nat
  queueFamily : Nat := 0
  /-- The lanes that exist: all, except in the last subgroup of a workgroup that is not a multiple of
  the subgroup size. -/
  active  : Nat → Nat → Fin sgSize → Bool := fun _ _ _ => true
  regs    : Nat → Nat → Fin sgSize → List (Id × Value)
  mem     : Mem

namespace Dispatch

variable (D : Dispatch)

def env (w g : Nat) : Env :=
  { memMode := .free, queueFamily := D.queueFamily, workgroup := w, subgroup := g }

def start (w g : Nat) : State D.sgSize := init D.prog (D.active w g) (D.regs w g) D.mem

/-- The host is a thread of its own, on no queue the shader runs on. -/
def host : ThreadId := ⟨D.queueFamily + 1, 0, 0, 0⟩

/-- Descriptors, which the host can write and read. -/
def hostVisible (sc : StorageClass) : Bool := !sc.isInvocationPrivate && sc != .workgroup

/-- Location, width and initial value of every cell of the descriptors. -/
def cells : List (MemLoc × Nat × Option UInt64) :=
  (D.mem.filter fun b => hostVisible b.sc).flatMap fun b => b.cells.zipIdx.map fun (c, i) =>
    (⟨b.sc, b.binding, i * b.ty.bytes⟩, b.ty.bytes, c.map (⟨·⟩))

/-- Everything that varies between executions besides the memory model's witness. -/
structure Runs where
  trace : Fin D.numWg → Fin D.sgPerWg → List Emit
  /-- Dynamic instances of the workgroup barriers. -/
  sites : Fin D.numWg → Fin D.sgPerWg → List (Dyn × Nat)
  final : Fin D.numWg → Fin D.sgPerWg → State D.sgSize
  /-- What the host reads back. -/
  out   : MemLoc → UInt64

/-- Number the events of one thread from `po`. -/
def hostEvents (kinds : List EventKind) (po : Nat) : List Emit := kinds.zipIdx.map fun (k, i) =>
  { thread := D.host, poIndex := po + i, kind := k, memScope := .device, memSem := .none }

def hostWrites : List EventKind := D.cells.filterMap fun (l, w, c) => c.map fun v => .write l w v false

/-- Host writes, then availability and visibility in the device domain. -/
def pre : List Emit := D.hostEvents (D.hostWrites ++ [.deviceAvail, .deviceVis]) 0

/-- Availability and visibility in the device domain, then host reads. -/
def post (out : MemLoc → UInt64) : List Emit :=
  D.hostEvents ([.deviceAvail, .deviceVis] ++ D.cells.map fun (l, w, _) => .read l w (out l) false)
    D.pre.length

/-- Number of workgroup barriers the thread of `e` executed before `e`. -/
def ordinal (tr : List Emit) (e : Emit) : Nat :=
  tr.countP fun x => x.thread == e.thread && isWgBarrier x.kind && decide (x.poIndex < e.poIndex)

/-- Give a workgroup barrier its ordinal as instance number. Within a subgroup `Simt` counts barriers of
every scope; across subgroups only those of the workgroup correspond. -/
def renumber (tr : List Emit) (e : Emit) : Emit :=
  if isWgBarrier e.kind then { e with kind := .controlBarrier (ordinal tr e) .workgroup } else e

def shader (R : D.Runs) : List Emit := (List.finRange D.numWg).flatMap fun w =>
  (List.finRange D.sgPerWg).flatMap fun g => (R.trace w g).map (renumber (R.trace w g))

/-- All events, in one list. The order carries no meaning: `Memory.Exec` refers to events by index. -/
def graph (R : D.Runs) : List Emit := D.pre ++ D.shader R ++ D.post R.out

/-- Submission synchronizes the device-domain operations before the dispatch with every shader event,
and completion every shader event with the availability operation after it. -/
def ssw (R : D.Runs) : List (Nat × Nat) :=
  let k := D.pre.length
  (List.range (D.shader R).length).flatMap fun i =>
    [(k - 2, k + i), (k - 1, k + i), (k + i, k + (D.shader R).length)]

/-- The reference of an access is the variable or descriptor it goes through. -/
def refOf (e : Emit) : Nat := match e.kind with
  | .read l .. | .write l .. | .rmw l .. => l.binding * 2 ^ 32 + l.storageClass.toWord.toNat
  | _ => 0

/-- Initial memory holds the push constants and other invocation-private inputs. It is arbitrary
elsewhere: descriptors are written by the host, and `Workgroup` memory starts undefined. -/
def InitOk (init : Cell → UInt8) : Prop :=
  ∀ b ∈ D.mem, b.sc.isInvocationPrivate = true → ∀ i v, b.cells[i]? = some (some v) →
    ∀ t k, k < b.ty.bytes → (init ⟨.invocation t, .bound b.sc b.binding, i * b.ty.bytes + k⟩).toNat = byteOf ⟨v⟩ k

end Dispatch

/-- Number of workgroup barriers of a thread in a trace. -/
def wgBarriers (tr : List Emit) (θ : ThreadId) : Nat :=
  tr.countP fun x => x.thread == θ && isWgBarrier x.kind

/-- A consistent execution of a compute dispatch under the subgroup model `pol`. -/
structure VulkanDispatchExec (pol : SimtStepPolicy) (D : Dispatch) (R : D.Runs) (ex : Memory.Exec) :
    Prop where
  /-- Every subgroup executes the program to its end. -/
  run : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), SiteExec pol (D.env w g) D.prog (D.start w g) (R.trace w g) (R.sites w g) (R.final w g)
  done : ∀ w g, (R.final w g).core.done ∧ (R.final w g).core.ub = none
  /-- The subgroups of a workgroup execute the same dynamic instances of workgroup barriers, … -/
  aligned : ∀ w g g', R.sites w g = R.sites w g'
  /-- … and every invocation takes part in each. -/
  together : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg) t, D.active w g t = true →
    wgBarriers (R.trace w g) ((D.env w g).tid t) = (R.sites w g).length
  events : ex.events = toGraph (D.graph R)
  refs : ex.refs = (D.graph R).map Dispatch.refOf
  /-- No two bindings of the dispatch alias. -/
  layout : ex.layout = .distinct
  ssw : ex.ssw = D.ssw R
  chains : ex.chains = true
  init : D.InitOk ex.init
  consistent : VulkanConsistent ex

/-- **Weaker subgroup models admit more dispatches.** With `CM ≤ SM ≤ SCF ≤ SSO`: what holds of every
execution under `SSO` holds under every direct model. The event graph is the same. -/
theorem vulkanDispatch_mono {p q : SimtStepPolicy} (h : p.weakensTo q = true) {D : Dispatch}
    {R : D.Runs} {ex : Memory.Exec} (he : VulkanDispatchExec p D R ex) :
    ∃ R' : D.Runs, R'.trace = R.trace ∧ R'.sites = R.sites ∧ R'.out = R.out ∧
      (∀ w g, (R'.final w g).core = (R.final w g).core) ∧ VulkanDispatchExec q D R' ex := by
  have hm := fun (w : Fin D.numWg) (g : Fin D.sgPerWg) => (he.run w g).mono h
  let R' : D.Runs := { R with final := fun w g => Classical.choose (hm w g) }
  have hf : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), SiteExec q (D.env w g) D.prog (D.start w g) (R.trace w g) (R.sites w g)
      (R'.final w g) ∧ (R'.final w g).core = (R.final w g).core := fun w g => Classical.choose_spec (hm w g)
  refine ⟨R', rfl, rfl, rfl, fun w g => (hf w g).2, ?_⟩
  exact { he with
    run := fun w g => (hf w g).1
    done := fun w g => by rw [(hf w g).2]; exact he.done w g }

theorem vulkanDispatch_sso {p : SimtStepPolicy} {D : Dispatch} {R : D.Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec p D R ex) : ∃ R' : D.Runs, R'.trace = R.trace ∧ R'.sites = R.sites ∧
      R'.out = R.out ∧ (∀ w g, (R'.final w g).core = (R.final w g).core) ∧
      VulkanDispatchExec SSO D R' ex := vulkanDispatch_mono (weakensTo_sso p) he

/-- **Every value a load returned is justified**: byte `k` of a read is the byte its source in `ex.src`
wrote there, or that of initial memory. -/
theorem read_justified {p : SimtStepPolicy} {D : Dispatch} {R : D.Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec p D R ex) {r k : Nat} (hr : ex.R r) (hk : k < (ex.ev r).width) :
    match ex.src r k with
    | none => byteOf (ex.ev r).readVal k = (ex.init ((ex.ev r).cell ex.layout k)).toNat
    | some w => ex.W w ∧ (ex.ev w).touches ex.layout ((ex.ev r).cell ex.layout k) = true ∧
        byteOf (ex.ev r).readVal k = (ex.ev w).writtenByte ex.layout ((ex.ev r).cell ex.layout k) := by
  have h := he.consistent.wf.rfSource r hr.1 k (by simpa [MemEvent.readWidth, hr.2] using hk)
  split
  · rename_i hs
    rw [hs] at h
    simp only [Memory.Exec.srcOk, beq_iff_eq] at h
    exact h.symm
  · rename_i w hs
    rw [hs] at h
    simp only [Memory.Exec.srcOk, Bool.and_eq_true, beq_iff_eq, Nat.blt, Nat.ble_eq] at h
    exact ⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2, h.2.symm⟩

#leanspv_verify_axioms vulkanDispatch_mono
#leanspv_verify_axioms vulkanDispatch_sso
#leanspv_verify_axioms read_justified

end LeanSpv.Vulkan
