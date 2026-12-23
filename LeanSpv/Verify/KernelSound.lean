import LeanSpv.Binary.ValidateComplete
import LeanSpv.Lift.LiftModule
import LeanSpv.Verify.Epochs

/-!
# From a `.spv` binary to theorems about its executions (`LeanSpv.Verify.KernelSound`)

`compile` takes the words of a binary through the decoder, the complete validator (`validateVulkanComplete`) and the
lifter. It evaluates in the kernel, so `compile ws = some …`
is a theorem about the binary itself.

`Certified` is what remains to be shown of a dispatch of the lifted program. Every condition is about one
invocation at a time: its run finishes, its path meets those of the other lanes (`Meets`), and each access it makes
is allowed by an `Ownership` of shared memory. `kernel_sound` concludes, for every consistent
execution of the whole dispatch under every subgroup model: no undefined behaviour, no data race, and every
read returns the last write of an earlier barrier epoch.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Binary LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-! ## Binaries -/

/-- The stages between the words of a binary and a program: decoded module, validated view, lifted kernel. -/
structure Compiled where
  module : RawModule
  view   : ModuleView
  kernel : LiftedKernel

def compile (ws : Array UInt32) : Option Compiled := do
  let m ← (decodeWords ws).toOption
  let r ← (validateVulkanComplete m).toOption
  let k ← (lift r.view).toOption
  some ⟨m, r.view, k⟩

/-- What `compile` has checked. -/
structure Compiled.Ok (ws : Array UInt32) (c : Compiled) : Prop where
  decoded : decodeWords ws = .ok c.module
  accepted : validateVulkanComplete c.module = .ok ⟨c.module, c.view, .ofView c.view⟩
  /-- Every rule of the complete validator: layout, structured control flow, SSA form, types, interfaces. -/
  valid   : ValidVulkanComplete c.module c.view
  lifted  : lift c.view = .ok c.kernel

theorem compile_ok {ws : Array UInt32} {c : Compiled} (h : compile ws = some c) : c.Ok ws := by
  have opt : ∀ {ε α : Type} {x : Except ε α} {a : α}, x.toOption = some a → x = .ok a := by
    intro ε α x a hx
    cases x with
    | ok b => cases hx; rfl
    | error e => cases hx
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, h1, r, h2, k, h3, h4⟩ := h
  cases h4
  have h2' := opt h2
  obtain ⟨h5, h6, h7⟩ := validateVulkanComplete_sound h2'
  obtain ⟨m', v, Γ⟩ := r
  dsimp only at h5 h6 h7 h3
  subst h5 h6
  exact ⟨opt h1, h2', h7, opt h3⟩

/-- The parts of a lifted kernel that determine its dispatches. -/
structure Entry where
  prog      : Prog
  consts    : List (Id × Value)
  /-- Registers preloaded with components of built-ins. -/
  builtIns  : List (Id × BuiltInVar × Nat)
  localSize : Nat × Nat × Nat
  /-- Storage class, `Ptr.binding`, descriptor set and binding of each buffer. -/
  buffers   : List (StorageClass × Nat × Nat × Nat)
  deriving DecidableEq

def _root_.LeanSpv.Lift.LiftedKernel.entry (k : LiftedKernel) : Entry :=
  ⟨k.prog, k.consts, k.builtIns.map fun r => (r.reg, r.var, r.comp), k.localSize,
    k.buffers.map fun b => (b.sc, b.index, b.set, b.binding)⟩

/-- `ws` is a Vulkan compute module that satisfies every rule of the complete validator, and `e` is its entry point. -/
def CompilesTo (ws : Array UInt32) (e : Entry) : Prop := ∃ c : Compiled, c.Ok ws ∧ c.kernel.entry = e

theorem compilesTo {ws : Array UInt32} {e : Entry} (h : (compile ws).map (·.kernel.entry) = some e) :
    CompilesTo ws e := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, compile_ok h1, h2⟩

/-- A binary with a compiled entry point is valid. -/
theorem CompilesTo.valid {ws : Array UInt32} {e : Entry} (h : CompilesTo ws e) :
    ∃ m v, decodeWords ws = .ok m ∧ validateVulkanComplete m = .ok ⟨m, v, .ofView v⟩ ∧ ValidVulkanComplete m v :=
  let ⟨c, hc, _⟩ := h
  ⟨c.module, c.view, hc.decoded, hc.accepted, hc.valid⟩

/-- Registers of an invocation of a dispatch of `numWg` workgroups in a row. -/
def Entry.regs (e : Entry) (sgSize w g t : Nat) (numWg : Nat := 1) : List (Id × Value) :=
  e.builtIns.map (fun (r, v, c) => (r, .scalar (.u32 (BitVec.ofNat 32 (value v c))))) ++ e.consts
where
  value (v : BuiltInVar) (c : Nat) : Nat :=
    let k : LiftedKernel := { (default : LiftedKernel) with localSize := e.localSize }
    k.builtIn { groups := (numWg, 1, 1), sgSize } w g t v c

/-! ## Dispatches -/

variable {D : Dispatch}

/-- What has to be shown of the invocations of a dispatch, one at a time. `dec` says how the results of
collectives are read off the oracle; `part` which lanes come to a meeting point. -/
structure Certified (D : Dispatch) (M : Mem) (dec : Inv D → Results)
    (part : Fin D.numWg → Fin D.sgPerWg → Dyn × Nat → Fin D.sgSize → Bool) (O : Ownership D) : Prop where
  extent   : SameShape D.mem M
  barriers : fullBarriers D.prog = true
  meets    : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), Meets (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g)
  /-- In a run to the end, each access is allowed by `O`. -/
  owned    : ∀ (a : Inv D) o K r, laneN D.prog M (dec a) o K ((D.start a.w a.g).core.threads a.t) = some r →
    r.1.running = false → ∀ p e, r.2[p]? = some e → O.Ok a (epochOf r.2 p) e

variable {M : Mem} {dec : Inv D → Results}
  {part : Fin D.numWg → Fin D.sgPerWg → Dyn × Nat → Fin D.sgSize → Bool} {O : Ownership D}

/-- **No undefined behaviour**, under any subgroup model, whatever other subgroups and the memory model make
the loads return. -/
theorem Certified.safe (h : Certified D M dec part O) (pol : SimtStepPolicy) (w : Fin D.numWg) (g : Fin D.sgPerWg) :
    Safe pol (D.env w g) D.prog (D.start w g) :=
  (h.meets w g).safe rfl h.extent rfl pol

/-- The events of a dispatch execution are those of the invocations' runs, for oracles that agree on the
collectives. -/
theorem Certified.runs (h : Certified D M dec part O) {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol D R ex) : ∃ o : Inv D → Nat → Oracle,
      (∀ (a : Inv D), ∃ K r, laneN D.prog M (dec a) (o a) K ((D.start a.w a.g).core.threads a.t) = some r ∧
        r.1.running = false ∧ r.2 = events R a) ∧
      ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg) x t, part w g x t = true → Meeting D.prog x →
        Agreed D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g) (fun t => o ⟨w, g, t⟩) x := by
  obtain ⟨R', h1, -, -, -, h'⟩ := vulkanDispatch_sso he
  have key : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), ∃ o k, Vulkan.Runs (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g)
      (R'.trace w g) (R'.final w g).core o k := fun w g => subgroup_runs rfl (h.meets w g) h.extent rfl (h'.run w g).exec
  let o : Inv D → Nat → Oracle := fun a => Classical.choose (key a.w a.g) a.t
  have ho : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), ∃ k, Vulkan.Runs (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g)
      (R'.trace w g) (R'.final w g).core (fun t => o ⟨w, g, t⟩) k := fun w g => Classical.choose_spec (key w g)
  refine ⟨o, fun a => ?_, fun w g x t => ?_⟩
  · obtain ⟨k, hk⟩ := ho a.w a.g
    obtain ⟨K, r, hr, hf⟩ := (h.meets a.w a.g).finish a.t (o a)
    refine ⟨K, r, hr, hf, ?_⟩
    have := (hk.complete (h.meets a.w a.g) (h'.done a.w a.g).1).1 a.t K r hr hf
    rw [this]
    simp only [events, h1]; rfl
  · obtain ⟨k, hk⟩ := ho w g
    exact (hk.complete (h.meets w g) (h'.done w g).1).2 x t

theorem Certified.owned_runs (h : Certified D M dec part O) {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol D R ex) : Owned O R := by
  obtain ⟨o, h1, -⟩ := h.runs he
  intro a p e hp
  obtain ⟨K, r, hr, hf, hev⟩ := h1 a
  rw [← hev] at hp ⊢
  exact h.owned a (o a) K r hr hf p e hp

/-- **No data race.** -/
theorem Certified.raceFree (h : Certified D M dec part O) {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol D R ex) : VulkanRaceFree ex ∧ ¬ HasDataRace ex := by
  have hb := h.barriers
  simp only [fullBarriers, Bool.and_eq_true] at hb
  have := epoch_disjoint_dispatch_raceFree_and_deterministic he hb.1 ((h.owned_runs he).disjoint he.staged h.barriers)
  exact ⟨this.1, this.2.1⟩

/-- **A binary whose dispatch is certified is safe.** The binary passes the complete validator. Under every subgroup model, no subgroup execution of the
dispatch is undefined, no consistent execution has a data race, and in each a read returns the value of the
last write in an earlier epoch. -/
theorem kernel_sound {ws : Array UInt32} {en : Entry} (hc : CompilesTo ws en) (hp : D.prog = en.prog)
    (h : Certified D M dec part O) :
    (∃ m v, decodeWords ws = .ok m ∧ ValidVulkanComplete m v ∧
      ∃ k, lift v = .ok k ∧ D.prog = k.prog) ∧
    (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
      ∀ w r, ex.W w → ex.R r → (ex.ev w).sameFootprint ex.layout (ex.ev r) = true → D.stage R w < D.stage R r →
        (∀ w', ex.W w' → ex.sloc w' w → D.stage R w' = D.stage R w → w' ≠ w → ex.po w' w) →
        (∀ w', ex.W w' → ex.sloc w' w → D.stage R w < D.stage R w' →
          D.stage R r < D.stage R w' ∨ ex.po r w') →
        (ex.ev r).readVal = (ex.ev w).writtenVal := by
  obtain ⟨c, hok, he⟩ := hc
  refine ⟨⟨c.module, c.view, hok.decoded, hok.valid, c.kernel, hok.lifted, ?_⟩, h.safe, fun hx => ?_⟩
  · rw [hp, ← he]; rfl
  · have hb := h.barriers
    simp only [fullBarriers, Bool.and_eq_true] at hb
    exact epoch_disjoint_dispatch_raceFree_and_deterministic hx hb.1 ((h.owned_runs hx).disjoint hx.staged h.barriers)

#leanspv_verify_axioms compile_ok
#leanspv_verify_axioms CompilesTo.valid
#leanspv_verify_axioms Certified.runs
#leanspv_verify_axioms kernel_sound

end LeanSpv.Verify
