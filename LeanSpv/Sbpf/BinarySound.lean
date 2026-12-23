import LeanSpv.Sbpf.Emit
import LeanSpv.Sbpf.FreeRun
import LeanSpv.Sbpf.Steady

/-!
# From sBPF to the bytes of a Vulkan shader (`LeanSpv.Sbpf.BinarySound`)

`compileSbpfBytes_vulkan_refines_sbpf` is about the bytes that `compileSbpfBytes` returns and nothing in between: they
decode to a valid Vulkan compute module, and in every dispatch of that module — any number of workgroups, any subgroup
size, any SIMT-Step policy, any consistent execution of the Khronos memory model — no invocation has undefined
behaviour, there is no data race, and the host reads from each record the final state that `eval` computes.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Emit LeanSpv.Binary LeanSpv.Simt LeanSpv.Vulkan LeanSpv.Verify
open LeanSpv.Lift (LiftedKernel)

/-- `numWg` workgroups in a row, in subgroups of `n` invocations. -/
def rowShape (numWg n : Nat) : Lift.Shape := { groups := (numWg, 1, 1), sgSize := n }

/-- The dispatch of a lifted kernel on a storage buffer of 64-bit words. If `n` does not divide the size of a workgroup,
the last subgroup is not full. -/
def rowDispatch (k : LiftedKernel) (numWg n : Nat) (c : Cells) : Dispatch where
  prog := k.prog
  numWg := numWg
  sgPerWg := k.numSubgroups (rowShape numWg n)
  sgSize := n
  active _ g t := k.active (rowShape numWg n) g t
  regs w g t := k.regs (rowShape numWg n) w g t
  mem := ssbo c
  hostTy _ := .u64

/-- The buffer holds the inputs of `numWg` workgroups, and its indices fit into 32 bits. -/
structure Loads (p : SbpfCfgProg) (numWg : Nat) (inputs : Nat → Nat → SbpfInit) (c : Cells) : Prop where
  size : numWg * p.fields * 32 ≤ c.length
  addressable : c.length ≤ 2 ^ 32
  records : ∀ w, w < numWg → ∀ u, u < 32 → Record p w u (inputs w u) c

section
variable {k : LiftedKernel} {numWg n : Nat} {c : Cells} {p : SbpfCfgProg}

/-- Number of an invocation in its workgroup. -/
def lane (a : Inv (rowDispatch k numWg n c)) : Nat := a.g.val * n + a.t.val

/-- The built-ins of an invocation. -/
def inputsOf (k : LiftedKernel) (numWg n : Nat) (a : Inv (rowDispatch k numWg n c)) : LeanSpv.Emit.Inputs := fun v i =>
  BitVec.ofNat 32 (k.builtIn (rowShape numWg n) a.w.val a.g.val a.t.val v i)

theorem start_eq (a : Inv (rowDispatch k numWg n c)) (ha : k.active (rowShape numWg n) a.g a.t = true) :
    ((rowDispatch k numWg n c).start a.w a.g).core.threads a.t = kernelStart k (inputsOf k numWg n a) := by
  show ({ running := k.active (rowShape numWg n) a.g a.t, launched := k.active (rowShape numWg n) a.g a.t,
          dyn := .entry k.prog.entry, regs := k.regs (rowShape numWg n) a.w a.g a.t } : Thread) = _
  rw [ha]; rfl

theorem active_iff (hs : k.localSize = (32, 1, 1)) (a : Inv (rowDispatch k numWg n c)) :
    k.active (rowShape numWg n) a.g a.t = true ↔ lane a < 32 := by
  simp only [LiftedKernel.active, LiftedKernel.wgSize, hs, decide_eq_true_eq, rowShape, lane]

theorem sourceStart_builtins (a : Inv (rowDispatch k numWg n c)) :
    sourceStart (sbpfInterface p) (compileSbpfWave32 p) (inputsOf k numWg n a) =
      { dyn := .entry (compileSbpfWave32 p).entry, regs := (sbpfInterface p).regs (builtins a.w.val (lane a)) } := by
  have hw : a.w.val % numWg = a.w.val := Nat.mod_eq_of_lt a.w.isLt
  have h : (sbpfInterface p).regs (fun b => inputsOf k numWg n a (inputOf b).1 (inputOf b).2) =
      (sbpfInterface p).regs (builtins a.w.val (lane a)) := by
    simp only [Interface.regs, sbpfInterface, List.map_append, List.map_cons, List.map_nil, Preload.value, inputsOf, inputOf,
      LiftedKernel.builtIn, LiftedKernel.coord, rowShape, builtins, lane, hw]
    congr 1
    apply List.ext_getElem <;> simp
  simp only [sourceStart, h]

theorem inv_ext {a b : Inv (rowDispatch k numWg n c)} (h1 : a.w.val = b.w.val) (h2 : lane a = lane b) : a = b := by
  obtain ⟨w, g, t⟩ := a
  obtain ⟨w', g', t'⟩ := b
  simp only [lane] at h1 h2
  have ht : t.val < n := t.isLt
  have ht' : t'.val < n := t'.isLt
  have e1 : (g.val * n + t.val) / n = g.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
  have e2 : (g'.val * n + t'.val) / n = g'.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht', Nat.add_zero]
  have hg : g = g' := Fin.ext (by rw [← e1, ← e2, h2])
  subst hg
  have : t = t' := Fin.ext (by omega)
  subst this
  have : w = w' := Fin.ext h1
  subst this; rfl

/-- The words of an invocation: its record, if it exists. -/
def words (p : SbpfCfgProg) (a : Inv (rowDispatch k numWg n c)) (i : Nat) : Bool :=
  decide (lane a < 32) && owns p a.w.val (lane a) i

theorem group_le {w numWg F : Nat} (h : w < numWg) : (w + 1) * F * 32 ≤ numWg * F * 32 :=
  Nat.mul_le_mul_right 32 (Nat.mul_le_mul_right _ h)

/-- Compiled lanes keep to their records, end whatever they load, and alone compute `eval`. -/
theorem separate {ws : Array UInt32} {co : Compiled} (he : Emitted (sbpfInterface p) (compileSbpfWave32 p) ws co)
    (hk : k = co.kernel) (hw : p.Runnable) {inputs : Nat → Nat → SbpfInit} (hi : Loads p numWg inputs c) :
    ∃ G, Separate (rowDispatch k numWg n c) c (words p) G ∧
      ∀ a, lane a < 32 → Record p a.w.val (lane a) (eval p (inputs a.w.val (lane a))) (G a) := by
  subst hk
  have hs : co.kernel.localSize = (32, 1, 1) := he.localSize
  have hg : ∀ a : Inv (rowDispatch co.kernel numWg n c), (a.w.val + 1) * p.fields * 32 ≤ 2 ^ 32 := fun a =>
    Nat.le_trans (group_le a.w.isLt) (Nat.le_trans hi.size hi.addressable)
  have hq : ∀ a : Inv (rowDispatch co.kernel numWg n c), lane a < 32 → words p a = owns p a.w.val (lane a) := fun a ha => by
    funext i; simp only [words, ha, decide_true, Bool.true_and]
  have solo : ∀ a : Inv (rowDispatch co.kernel numWg n c), ∃ G, (∃ m F, Simt.Runs (words p a) co.kernel.prog m
      (((rowDispatch co.kernel numWg n c).start a.w a.g).core.threads a.t) c F G ∧ F.running = false) ∧
      (lane a < 32 → Record p a.w.val (lane a) (eval p (inputs a.w.val (lane a))) G) := by
    intro a
    by_cases ha : lane a < 32
    · have := lane_finishes hw ha (hg a) (hi.records _ a.w.isLt _ ha)
      rw [← sourceStart_builtins a] at this
      obtain ⟨m, F, G, h1, h2, h3⟩ := he.finishes _ this
      refine ⟨G, ⟨m, F, ?_, h2⟩, fun _ => h3⟩
      rw [hq a ha, start_eq a ((active_iff hs a).mpr ha)]; exact h1
    · refine ⟨c, ⟨0, _, .refl _ _, ?_⟩, fun h => absurd h ha⟩
      show co.kernel.active (rowShape numWg n) a.g a.t = false
      rw [← Bool.not_eq_true, active_iff hs]; exact ha
  refine ⟨fun a => (solo a).choose, ⟨rfl, rfl, welded_plain he.welded, fun a b i hne h => ?_, fun a => ?_,
    fun a => (solo a).choose_spec.1⟩, fun a => (solo a).choose_spec.2⟩
  · rw [← Bool.not_eq_true]
    intro h'
    simp only [words, owns, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h h'
    exact hne (inv_ext (h.2.2.symm.trans h'.2.2) (h.2.1.symm.trans h'.2.1))
  · by_cases ha : lane a < 32
    · have := lane_ends (M := ssbo c) hw ha (hg a) (hi.records _ a.w.isLt _ ha) rfl
      rw [← sourceStart_builtins a] at this
      rw [hq a ha, start_eq a ((active_iff hs a).mpr ha)]
      exact he.ends _ this
    · refine .stop ?_
      show co.kernel.active (rowShape numWg n) a.g a.t = false
      rw [← Bool.not_eq_true, active_iff hs]; exact ha

/-- Every lane of a workgroup is an invocation. -/
theorem exists_inv (hs : k.localSize = (32, 1, 1)) (hn : 0 < n) {w u : Nat} (hw : w < numWg) (hu : u < 32) :
    ∃ a : Inv (rowDispatch k numWg n c), a.w.val = w ∧ lane a = u := by
  have h1 : u / n < k.numSubgroups (rowShape numWg n) := by
    simp only [LiftedKernel.numSubgroups, LiftedKernel.wgSize, hs, rowShape]
    rw [Nat.div_lt_iff_lt_mul hn]
    have := Nat.lt_div_mul_add (a := 32 * 1 * 1 + n - 1) hn
    omega
  exact ⟨⟨⟨w, hw⟩, ⟨u / n, h1⟩, ⟨u % n, Nat.mod_lt _ hn⟩⟩, rfl, by simp only [lane]; rw [Nat.mul_comm]; exact Nat.div_add_mod u n⟩

end

theorem sbpf_buffers (p : SbpfCfgProg) : interfaceBuffers (sbpfInterface p) = [(.storageBuffer, 0, 0, 0)] := by
  have h : ∀ {β : Type} (f : Id × Preload → Option β), (∀ r c, f (r, .const c) = none) →
      ((pool p).mapIdx fun i c => ((UInt32.ofNat (32 + i) : Id), Preload.const c)).filterMap f = [] := by
    intro β f hf
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    exact hf _ _
  unfold interfaceBuffers sbpfInterface
  rw [List.filterMap_append, h _ fun _ _ => rfl]
  rfl

/-- **The bytes of a compiled sBPF program compute what the sBPF machine computes, on Vulkan.**

If `compileSbpfBytes` returns `bs` for a runnable program `p`, then `bs` decodes to a module that satisfies the rules of
the Vulkan environment, with structured control flow and in SSA form, and lifts to a kernel `k` with one storage buffer.
Dispatch `k` on any number of workgroups, in subgroups of any size `n`, over a buffer that holds the inputs. Then

* no subgroup execution is undefined, under any SIMT-Step policy, even if loads return arbitrary values;
* under every policy there is an execution that is consistent in the Khronos Vulkan memory model;
* no execution that is consistent in the Khronos Vulkan memory model has a data race;
* in each, the host reads the final state `eval p (inputs w u)` from the record of lane `u` of workgroup `w`, and words
  outside the records of the dispatch are as before. -/
theorem compileSbpfBytes_vulkan_refines_sbpf {p : SbpfCfgProg} (hw : p.Runnable) {opts : Options} {bs : ByteArray}
    (h : compileSbpfBytes p opts = .ok bs) :
    ∃ m v k, decodeBytes bs = .ok (.little, m) ∧ validateVulkan m = .ok v ∧ ValidVulkanView m v ∧
      (∀ f ∈ v.functions, f.blocks ≠ [] → StructurallyValid (ofFunction f) ∧ Lift.SsaValid v f) ∧ Lift.lift v = .ok k ∧
      k.buffers.map (fun b => (b.sc, b.set, b.binding, b.index)) = [(.storageBuffer, 0, 0, 0)] ∧
      ∀ (numWg n : Nat) (inputs : Nat → Nat → SbpfInit) (c : Cells), 0 < n → Loads p numWg inputs c →
        let D := rowDispatch k numWg n c
        (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
        (∀ pol, ∃ R ex, VulkanDispatchExec pol D R ex) ∧
        ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex →
          Memory.VulkanRaceFree ex ∧ ¬ Memory.HasDataRace ex ∧
          (∀ w, w < numWg → ∀ u, u < 32 → ∀ j, j < p.fields →
            R.out (wordLoc (slot p w u j)) = ⟨(eval p (inputs w u)).field j⟩) ∧
          ∀ i x, numWg ≤ i / 32 / p.fields → c[i]? = some (some x) → R.out (wordLoc i) = ⟨x⟩ := by
  obtain ⟨m, co, h1, he, hm⟩ := emitSimtBytes_sound h
  have hok := he.ok
  refine ⟨m, co.view, co.kernel, h1, hm ▸ hok.accepted, hm ▸ hok.valid, hok.shape, hok.lifted, he.buffers.trans (sbpf_buffers p), fun numWg n inputs c hn hi => ?_⟩
  · obtain ⟨G, hsep, hG⟩ := separate (k := co.kernel) (n := n) he rfl hw hi
    refine ⟨hsep.sound.1, hsep.inhabited (he.steady (compileSbpf_steady p)), fun {pol R ex} hex => ?_⟩
    obtain ⟨r1, r2, r3, r4⟩ := hsep.sound.2 hex
    refine ⟨r1, r2, fun w hwg u hu j hj => ?_, fun i x hx hc => ?_⟩
    · obtain ⟨a, rfl, rfl⟩ := exists_inv (k := co.kernel) (c := c) he.localSize hn hwg hu
      refine r3 a _ _ ?_ (hG a hu j hj)
      simp only [words, hu, decide_true, Bool.true_and, owns_slot hu hj]
    · refine r4 i x (fun a => ?_) hc
      have : ¬ i / 32 / p.fields = a.w.val := by have : a.w.val < numWg := a.w.isLt; omega
      simp [words, owns, this]

#leanspv_verify_axioms compileSbpfBytes_vulkan_refines_sbpf

end LeanSpv.Sbpf
