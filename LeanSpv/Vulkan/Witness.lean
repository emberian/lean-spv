import LeanSpv.Vulkan.Dispatch
import LeanSpv.Memory.Decide

/-!
# Exhibiting dispatch executions (`LeanSpv.Vulkan.Witness`)

A `Plan` names one execution of a dispatch: the scheduler's choices in each subgroup, with the values the
loads return, and the witness of the memory model. `Plan.sound` turns a successful check, which the kernel
can evaluate, into a `VulkanDispatchExec`. The policy is `Lockstep` unless another is given, so that the plan
is one of every subgroup model (`Plan.sound_all`).
-/

namespace LeanSpv.Vulkan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory

section
variable {n : Nat} {pol : SimtStepPolicy} {env : Env} {prog : Prog}

/-- Tabulate the lanes. A chain of `setLane`s is slow to evaluate. -/
def State.tabulate (s : State n) : State n :=
  let v := List.ofFn s.core.threads
  { s with core := { s.core with threads := fun t => v[t.val]?.getD (s.core.threads t) } }

theorem State.tabulate_eq (s : State n) : State.tabulate s = s := by
  obtain ⟨⟨th, _, _, _⟩, _⟩ := s
  simp [State.tabulate]

/-- `runChoices` with the dynamic instances of the workgroup barriers. -/
def runSites (pol : SimtStepPolicy) (env : Env) (prog : Prog) : List (Choice n) → State n →
    List Emit → List (Dyn × Nat) → Option (State n × List Emit × List (Dyn × Nat))
  | [], s, tr, σ => some (s, tr, σ)
  | c :: cs, s, tr, σ => match step pol env prog s c with
    | none => none
    | some (s', ev) => runSites pol env prog cs (State.tabulate s') (tr ++ ev) (σ ++ wgSite prog s c)

theorem runSites_sound {s₀ : State n} : ∀ {cs : List (Choice n)} {s : State n} {tr : List Emit}
    {σ : List (Dyn × Nat)} {r : State n × List Emit × List (Dyn × Nat)},
    SiteExec pol env prog s₀ tr σ s → runSites pol env prog cs s tr σ = some r →
    SiteExec pol env prog s₀ r.2.1 r.2.2 r.1
  | [], _, _, _, _, h, hr => by cases hr; exact h
  | c :: cs, s, tr, σ, r, h, hr => by
    simp only [runSites] at hr
    split at hr
    · cases hr
    · rename_i s' ev hs
      rw [State.tabulate_eq] at hr
      exact runSites_sound (h.snoc c hs) hr

end

/-- One execution of `D`. -/
structure Plan (D : Dispatch) where
  choices : Nat → Nat → List (Choice D.sgSize)
  /-- What the host reads back. -/
  out     : MemLoc → UInt64
  rf      : List (List (Option Nat))
  co      : List Nat
  init    : Cell → UInt8 := fun _ => 0

namespace Plan

section
variable {D : Dispatch} (P : Plan D) (pol : SimtStepPolicy := Lockstep)

def result (w g : Nat) : Option (State D.sgSize × List Emit × List (Dyn × Nat)) :=
  runSites pol (D.env w g) D.prog (P.choices w g) (D.start w g) [] []

def runs : D.Runs where
  trace w g := ((P.result pol w g).map (·.2.1)).getD []
  sites w g := ((P.result pol w g).map (·.2.2)).getD []
  final w g := ((P.result pol w g).map (·.1)).getD (D.start w g)
  out := P.out

def exec : Memory.Exec where
  events := toGraph (D.graph (P.runs pol))
  rf := P.rf
  co := P.co
  init := P.init
  refs := (D.graph (P.runs pol)).map Dispatch.refOf
  ssw := D.ssw (P.runs pol)

/-- The subgroups run to their ends and meet at the same barriers. -/
def runsOk : Bool :=
  (List.finRange D.numWg).all fun w => (List.finRange D.sgPerWg).all fun g => match P.result pol w g with
    | none => false
    | some (s, tr, σ) =>
      ((List.finRange D.sgSize).all fun t => !(s.core.threads t).running &&
        (!D.active w g t || wgBarriers tr ((D.env w g).tid t) == σ.length)) &&
      s.core.ub.isNone && (List.finRange D.sgPerWg).all fun g' => (P.runs pol).sites w g' == σ

end

variable {D : Dispatch} {P : Plan D} {pol : SimtStepPolicy}

/-- No push constants or other invocation-private inputs, on which `init` would have to agree. -/
def noPrivate (D : Dispatch) : Bool := D.mem.all fun b => !b.sc.isInvocationPrivate

theorem sound (h1 : P.runsOk pol = true) (h2 : noPrivate D = true) (h3 : VulkanConsistent (P.exec pol)) :
    VulkanDispatchExec pol D (P.runs pol) (P.exec pol) := by
  simp only [runsOk, List.all_eq_true, List.mem_finRange, forall_const] at h1
  have key : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), ∃ r, P.result pol w g = some r ∧
      (∀ t, (r.1.core.threads t).running = false ∧
        (D.active w g t = true → wgBarriers r.2.1 ((D.env w g).tid t) = r.2.2.length)) ∧
      r.1.core.ub = none ∧ ∀ g', (P.runs pol).sites w g' = r.2.2 := by
    intro w g
    have h := h1 w g
    split at h
    · cases h
    · rename_i s tr σ hr
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Bool.not_eq_true',
        Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      refine ⟨_, hr, fun t => ⟨(h.1.1 t).1, fun ha => ?_⟩, h.1.2, h.2⟩
      rcases (h.1.1 t).2 with hx | hx
      · rw [hx] at ha; cases ha
      · exact hx
  exact {
    run := fun w g => by
      obtain ⟨r, hr, -⟩ := key w g
      simp only [runs, hr, Option.map_some, Option.getD_some]
      exact runSites_sound .nil hr
    done := fun w g => by
      obtain ⟨r, hr, h, hu, -⟩ := key w g
      simp only [runs, hr, Option.map_some, Option.getD_some]
      exact ⟨fun t => (h t).1, hu⟩
    aligned := fun w g g' => by
      obtain ⟨r, -, -, -, h⟩ := key w g
      rw [h g, h g']
    together := fun w g t ha => by
      obtain ⟨r, hr, h, -⟩ := key w g
      simp only [runs, hr, Option.map_some, Option.getD_some]
      exact (h t).2 ha
    events := rfl
    refs := rfl
    layout := rfl
    ssw := rfl
    chains := rfl
    init := fun b hb hp => by
      have := List.all_eq_true.mp h2 b hb
      rw [hp] at this; cases this
    consistent := h3 }

/-- **A plan in lockstep is an execution under every subgroup model**, with the same events and the same results. -/
theorem sound_all (h1 : P.runsOk = true) (h2 : noPrivate D = true) (h3 : VulkanConsistent P.exec) (pol : SimtStepPolicy) :
    ∃ R : D.Runs, R.trace = P.runs.trace ∧ R.sites = P.runs.sites ∧ R.out = P.runs.out ∧
      VulkanDispatchExec pol D R P.exec :=
  let ⟨R, h4, h5, h6, _, h7⟩ := vulkanDispatch_mono (lockstep_weakensTo pol) (sound h1 h2 h3)
  ⟨R, h4, h5, h6, h7⟩

end Plan

/-- Every byte of a 32-bit read comes from write `w`. -/
def from4 (w : Nat) : List (Option Nat) := [some w, some w, some w, some w]
/-- Every byte of a 32-bit read comes from initial memory. -/
def init4 : List (Option Nat) := [none, none, none, none]

#leanspv_verify_axioms Plan.sound
#leanspv_verify_axioms Plan.sound_all

end LeanSpv.Vulkan
