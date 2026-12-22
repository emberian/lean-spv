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

/-- No event of the list is a control barrier. -/
def NoBarrier (evs : List Proto) : Prop := ∀ p ∈ evs, ∀ d s, p.1 ≠ .controlBarrier d s

theorem NoBarrier.nil : NoBarrier [] := fun _ h => by cases h
theorem NoBarrier.append {a b : List Proto} (ha : NoBarrier a) (hb : NoBarrier b) : NoBarrier (a ++ b) :=
  fun p h => (List.mem_append.mp h).elim (ha p) (hb p)

theorem readEvent_kind (p : Ptr) (v : BitVec 64) (acc : Access) : NoBarrier (readEvent p v acc) := by
  unfold readEvent; split <;> simp [NoBarrier]
theorem writeEvent_kind (p : Ptr) (v : BitVec 64) (acc : Access) : NoBarrier (writeEvent p v acc) := by
  unfold writeEvent; split <;> simp [NoBarrier]
theorem rmwEvent_kind (p : Ptr) (v w : BitVec 64) (acc : Access) : NoBarrier (rmwEvent p v w acc) := by
  unfold rmwEvent; split <;> simp [NoBarrier]

theorem loadAll_kind {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem} {p : Ptr} {acc : Access} :
    ∀ {l : MemLayout} {r : List Scalar × List Proto}, loadAll mode rv th mem p acc l = .ok r → NoBarrier r.2
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    simp only [loadAll, Res.bind_eq_ok] at h
    obtain ⟨_, -, _, h1, h⟩ := h
    cases h; exact (readEvent_kind _ _ _).append (loadAll_kind h1)

theorem storeAll_kind {p : Ptr} {acc : Access} : ∀ {l : MemLayout} {xs : List Scalar} {th : Thread} {mem : Mem}
    {r : Mem × Mem × List Proto}, storeAll p acc l xs th mem = .ok r → NoBarrier r.2.2
  | [], [], _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, _, _, _, h => by
    simp only [storeAll, Res.bind_eq_ok] at h
    obtain ⟨_, -, _, -, _, h1, h⟩ := h
    cases h; exact (writeEvent_kind _ _ _).append (storeAll_kind h1)
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h

theorem execInstr_kind {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem} {i : Instr}
    {r : Thread × Mem × List Proto} (h : execInstr mode rv th mem i = .ok r) : NoBarrier r.2.2 := by
  cases i <;> simp only [execInstr, Res.bind_eq_ok] at h
  case atomicCompareExchange =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact rmwEvent_kind _ _ _ _
    · cases h; exact readEvent_kind _ _ _
  case compositeExtract =>
    obtain ⟨v, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases h; exact .nil
    · cases h
  case «variable» => split at h <;> cases h; exact .nil
  case convertPtrToU =>
    obtain ⟨_, -, _, -, h⟩ := h
    split at h <;> cases h; exact .nil
  case load => obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; exact readEvent_kind _ _ _
  case store => obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact writeEvent_kind _ _ _
  case atomicRmw => obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact rmwEvent_kind _ _ _ _
  case loadComposite => obtain ⟨_, -, _, -, _, h1, h⟩ := h; cases h; exact loadAll_kind h1
  case storeComposite =>
    obtain ⟨_, -, _, -, _, -, _, -, _, h1, h⟩ := h; cases h; exact storeAll_kind h1
  case copyMemory =>
    obtain ⟨_, -, _, -, _, -, _, -, _, h1, _, h2, h⟩ := h
    cases h; exact (loadAll_kind h1).append (storeAll_kind h2)
  case memoryBarrier => cases h; simp [NoBarrier]
  all_goals first
    | (cases h; done)
    | (cases h; exact .nil)
    | (obtain ⟨_, -, h⟩ := h; cases h; exact .nil)
    | (obtain ⟨_, -, _, -, h⟩ := h; cases h; exact .nil)
    | (obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; exact .nil)
    | (obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases h; exact .nil)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact .nil)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact .nil)

theorem laneExec_kind {mode : MemMode} {rv : Oracle} {th : Thread} {mem : Mem}
    {r : Thread × Mem × List Proto} (h : laneExec prog mode rv th mem = .ok r) : NoBarrier r.2.2 := by
  unfold laneExec at h
  split at h
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h; exact .nil
  · exact execInstr_kind h
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h; exact .nil
  · cases h

/-- Lane steps emit no control barriers. -/
theorem laneStep_kind (t : Fin n) (rv : Oracle) (c : Core n) :
    ∀ e ∈ (laneStep env prog t rv c).2, isWgBarrier e.kind = false := by
  unfold laneStep
  split
  · simp
  · rename_i hx
    intro e he
    obtain ⟨-, a, ha⟩ := emits_mem he
    have := laneExec_kind hx _ ha
    unfold isWgBarrier
    split
    · rename_i hk; exact absurd hk (this _ _)
    · rfl

theorem runLanes_kind : ∀ (o : List (Fin n × Oracle)) (c : Core n),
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

theorem step_defined {s s' : State n} {ev : List Emit} {c : Choice n}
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

/-- A step that executes a workgroup barrier emits one of its events, unless it is undefined. -/
theorem wgSite_emits {s s' : State n} {ev : List Emit} {c : Choice n}
    (h : step pol env prog s c = some (s', ev)) (hs : wgSite prog s c ≠ [])
    (hub : s'.core.ub = none) : ∃ e ∈ ev, isWgBarrier e.kind = true := by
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
        obtain ⟨hs', rfl⟩ := h
        rw [← hs'] at hub
        simp only [groupStep] at hub ⊢
        split at hub
        · cases hub
        rename_i hall
        rw [ite_eq_right hall]
        refine ⟨_, List.mem_map.mpr ⟨t, mem_lanes.mpr ?_, rfl⟩, rfl⟩
        simp [Core.atSite, hen.1.2]
      · exact absurd rfl hs
    · cases h

/-- A defined execution that emits no workgroup barrier executes none. -/
theorem SiteExec.of_exec {s s' : State n} {tr : List Emit} (h : Simt.Exec pol env prog s tr s')
    (hk : ∀ e ∈ tr, isWgBarrier e.kind = false) (hub : s'.core.ub = none) :
    SiteExec pol env prog s tr [] s' := by
  induction h with
  | nil => exact .nil
  | @snoc tr ev s' s'' c _ hs ih =>
    have h0 : wgSite prog s' c = [] := Classical.byContradiction fun hne => by
      obtain ⟨e, he, hw⟩ := wgSite_emits hs hne hub
      rw [hk e (List.mem_append.mpr (.inr he))] at hw; cases hw
    have := SiteExec.snoc c (ih (fun e he => hk e (List.mem_append.mpr (.inl he))) (step_defined hs)) hs
    rwa [h0] at this

/-- `exec_mono` for executions with barrier instances. -/
theorem SiteExec.mono {p q : SimtStepPolicy} (h : p.weakensTo q = true) {s s' : State n}
    {tr : List Emit} {σ : List (Dyn × Nat)} (he : SiteExec p env prog s tr σ s')
    (hub : s'.core.ub = none) : ∃ s₂, SiteExec q env prog s tr σ s₂ ∧ s₂.core = s'.core := by
  suffices ∃ s₂, SiteExec q env prog s tr σ s₂ ∧ Sim q prog s' s₂ from
    let ⟨s₂, h1, h2⟩ := this; ⟨s₂, h1, h2.core⟩
  induction he with
  | nil => exact ⟨s, .nil, rfl, fun _ hx _ => hx⟩
  | @snoc tr ev σ s' s'' c _ hs ih =>
    obtain ⟨s₂, h1, hsim⟩ := ih (step_defined hs)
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
      exact ⟨s₃, h1.trans (.of_exec h3 hk (by rw [hsim'.core]; exact hub)), hsim'⟩

end

/-! ## Dispatches -/

/-- A buffer as an array of `ty`: offset and value of every element. -/
def elements (ty : ElemTy) (bs : List (Option (BitVec 8))) : List (Nat × Option UInt64) :=
  (List.range (bs.length / ty.bytes)).map fun i =>
    (i * ty.bytes, (initialized ((bs.drop (ty.bytes * i)).take ty.bytes)).map (⟨ofLeBytes ·⟩))

theorem elements_ofWords {sc : StorageClass} {bi : Nat} {ty : ElemTy} {cells : List (Option (BitVec 64))}
    (h : ∀ v, some v ∈ cells → ty.trunc v = v) : elements ty (Buffer.ofWords sc bi ty cells).bytes =
      cells.zipIdx.map fun (c, i) => (i * ty.bytes, c.map (⟨·⟩)) := by
  have hb := ty.bytes_pos
  have hlen : (Buffer.ofWords sc bi ty cells).bytes.length / ty.bytes = cells.length := by
    rw [Buffer.ofWords_length, Nat.mul_div_cancel_left _ hb]
  unfold elements
  rw [hlen]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < cells.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq, true_and]
    obtain ⟨as, bs, g1, g2, -⟩ := flatMap_elemBytes_split (ty := ty) (List.getElem?_eq_getElem hi)
    have hl := elemBytes_length ty cells[i]
    have hd : ((Buffer.ofWords sc bi ty cells).bytes.drop (ty.bytes * i)).take ty.bytes = elemBytes ty cells[i] := by
      simp only [Buffer.ofWords, g2]
      rw [← g1, List.drop_left]
      exact List.take_left' hl
    rw [hd]
    cases hc : cells[i] with
    | none => cases ty <;> rfl
    | some v =>
      rw [elemBytes, initialized_map_some]
      simp only [Option.map_some, ofLeBytes_leBytes, h v (hc ▸ List.getElem_mem hi)]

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
  /-- The host reads and writes the descriptor with this `Ptr.binding` as an array of this type. Shaders
  may access the same bytes at other widths. -/
  hostTy  : Nat → ElemTy := fun _ => .u32

namespace Dispatch

variable (D : Dispatch)

def env (w g : Nat) : Env :=
  { memMode := .free, queueFamily := D.queueFamily, workgroup := w, subgroup := g }

def start (w g : Nat) : State D.sgSize := init D.prog (D.active w g) (D.regs w g) D.mem

/-- The host is a thread of its own, on no queue the shader runs on. -/
def host : ThreadId := ⟨D.queueFamily + 1, 0, 0, 0⟩

/-- Descriptors, which the host can write and read. -/
def hostVisible (sc : StorageClass) : Bool := !sc.isInvocationPrivate && sc != .workgroup

/-- Location, width and initial value of every element of the descriptors, as the host sees them. -/
def cells : List (MemLoc × Nat × Option UInt64) :=
  (D.mem.filter fun b => hostVisible b.sc).flatMap fun b =>
    (elements (D.hostTy b.binding) b.bytes).map fun (o, c) =>
      (⟨b.sc, b.binding, o⟩, (D.hostTy b.binding).bytes, c)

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
  ∀ b ∈ D.mem, b.sc.isInvocationPrivate = true → ∀ (i : Nat) (v : BitVec 8), b.bytes[i]? = some (some v) →
    ∀ t, init ⟨.invocation t, .bound b.sc b.binding, i⟩ = ⟨v⟩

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
  have hm := fun (w : Fin D.numWg) (g : Fin D.sgPerWg) => (he.run w g).mono h (he.done w g).2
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

#leanspv_verify_axioms elements_ofWords
#leanspv_verify_axioms vulkanDispatch_mono
#leanspv_verify_axioms vulkanDispatch_sso
#leanspv_verify_axioms read_justified

end LeanSpv.Vulkan
