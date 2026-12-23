import LeanSpv.Sbpf.ProgramSound
import LeanSpv.Memory.DrfTheorems

/-!
# The compiler is correct (`LeanSpv.Sbpf.Soundness`)

For every runnable program and all inputs of the 32 lanes, under every SIMT-Step policy:

* `compileSbpf_structured`: if the program's graph is structured, the output is valid structured control
  flow;
* `compileSbpf_safe_sso`, `compileSbpf_safe_all_policies`: no execution has undefined behaviour;
* `compileSbpf_refines_sbpf`: when all lanes have returned, the record of each lane holds the final
  state of `eval` on that lane's input, and nothing outside the workgroup's records has changed;
* `compileSbpf_completes`: every execution can be continued until all lanes have returned, so the
  previous statement is never about an empty set of executions;
* `compileSbpf_lane_isolation`, `compileSbpf_raceFree`: accesses of different lanes never overlap,
  and executions have no data race in the Vulkan memory model, without any barrier.

The buffer is only assumed to contain the inputs (`Loaded`); the rest of it is arbitrary, so the
statements hold for each workgroup of a dispatch that shares one buffer.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id MemEvent)
open LeanSpv.Simt

/-- The buffer holds the inputs of workgroup `g`, and its indices fit into 32 bits. -/
structure Loaded (p : SbpfCfgProg) (g : Nat) (inputs : Fin 32 → SbpfInit) (c : Cells) : Prop where
  size : (g + 1) * p.fields * 32 ≤ c.length
  addressable : c.length ≤ 2 ^ 32
  records : ∀ u : Fin 32, Record p g u (inputs u) c

/-- All lanes at the start of the compiled program. -/
def initState (p : SbpfCfgProg) (g : Nat) (c : Cells) : State 32 :=
  init (compileSbpfWave32 p) (fun _ => true) (fun u => (sbpfInterface p).regs (builtins g u)) (ssbo c)

theorem compileSbpf_structured {p : SbpfCfgProg} (h : p.WellFormed) :
    Cfg.checkStructuredCfgFast (compileSbpfWave32 p) = true := by
  rw [← (compile_shape p).checkStructuredCfgFast]; exact h.structured

theorem lanes_disjoint (p : SbpfCfgProg) (g : Nat) (u v : Fin 32) (i : Nat) (h : u ≠ v)
    (hi : owns p g u i = true) : owns p g v i = false :=
  owns_disjoint (fun e => h (Fin.ext e)) hi

/-- Every lane has a solo run that ends in the state `eval` computes. -/
theorem solo_start {p : SbpfCfgProg} (h : p.Runnable) {g : Nat} {inputs : Fin 32 → SbpfInit} {c : Cells}
    (hc : Loaded p g inputs c) :
    ∃ F G k, Solo (compileSbpfWave32 p) (fun u : Fin 32 => owns p g u) c F G k (initState p g c) ∧
      ∀ u : Fin 32, Record p g u (eval p (inputs u)) (G u) := by
  have hl := fun u : Fin 32 => lane_finishes h u.isLt (Nat.le_trans hc.size hc.addressable) (hc.records u)
  refine ⟨fun u => (hl u).choose_spec.choose, fun u => (hl u).choose_spec.choose_spec.choose,
    fun u => (hl u).choose, ⟨rfl, fun u => (hl u).choose_spec.choose_spec.choose_spec.2.1, c, rfl, rfl,
      fun _ _ => rfl, fun u => ⟨c, .refl _ _, (hl u).choose_spec.choose_spec.choose_spec.1⟩⟩,
    fun u => (hl u).choose_spec.choose_spec.choose_spec.2.2⟩

section
variable {p : SbpfCfgProg} (h : p.Runnable) {g : Nat} {inputs : Fin 32 → SbpfInit} {c : Cells}
  (hc : Loaded p g inputs c) {env : Env} (hm : env.memMode = .sc)
include h hc hm

/-- No division by zero, shift out of range, access out of bounds or other undefined behaviour, in any
interleaving of the lanes, whatever the inputs. -/
theorem compileSbpf_safe_sso : Safe SSO env (compileSbpfWave32 p) (initState p g c) := by
  obtain ⟨F, G, k, hs, -⟩ := solo_start h hc
  intro tr s' he
  obtain ⟨⟨_, h'⟩, -⟩ := hs.exec hm (lanes_disjoint p g) he
  exact h'.ub

theorem compileSbpf_safe_all_policies (pol : SimtStepPolicy) :
    Safe pol env (compileSbpfWave32 p) (initState p g c) :=
  safe_of_safe_sso (compileSbpf_safe_sso h hc hm) pol

/-- Complete executions compute `eval` in every lane and touch nothing else. -/
theorem compileSbpf_refines_sbpf {pol : SimtStepPolicy} {tr : List Emit} {s' : State 32}
    (he : Exec pol env (compileSbpfWave32 p) (initState p g c) tr s') (hd : s'.core.done) :
    ∃ c', s'.core.mem = ssbo c' ∧ c'.length = c.length ∧
      (∀ u : Fin 32, Record p g u (eval p (inputs u)) c') ∧
      ∀ i, i / 32 / p.fields ≠ g → c'[i]? = c[i]? := by
  obtain ⟨s'', he', hcore⟩ := exec_mono (weakensTo_sso pol) he
  obtain ⟨F, G, k, hs, hG⟩ := solo_start h hc
  obtain ⟨⟨_, h'⟩, -⟩ := hs.exec hm (lanes_disjoint p g) he'
  obtain ⟨c', h1, h2, h3, h4⟩ := h'.final (by rw [hcore]; exact hd)
  refine ⟨c', by rw [← hcore]; exact h1, h2, fun u k hk => ?_, fun i hi => h3 i fun u => ?_⟩
  · rw [h4 u _ (owns_slot u.isLt hk)]; exact hG u k hk
  · simp [owns, hi]

/-- The execution can always be finished. -/
theorem compileSbpf_completes {tr : List Emit} {s : State 32}
    (he : Exec SSO env (compileSbpfWave32 p) (initState p g c) tr s) :
    ∃ tr' s', Exec SSO env (compileSbpfWave32 p) s tr' s' ∧ s'.core.done := by
  obtain ⟨F, G, k, hs, -⟩ := solo_start h hc
  obtain ⟨⟨_, h'⟩, -⟩ := hs.exec hm (lanes_disjoint p g) he
  exact h'.completes hm (lanes_disjoint p g)

/-- Every access is to the record of the lane that performs it. -/
theorem compileSbpf_own {pol : SimtStepPolicy} {tr : List Emit} {s' : State 32}
    (he : Exec pol env (compileSbpfWave32 p) (initState p g c) tr s') :
    ∀ e ∈ tr, ∃ u : Fin 32, e.thread = env.tid u ∧ OwnEvent (owns p g u) e.kind := by
  obtain ⟨s'', he', -⟩ := exec_mono (weakensTo_sso pol) he
  obtain ⟨F, G, k, hs, -⟩ := solo_start h hc
  exact (hs.exec hm (lanes_disjoint p g) he').2

/-- The byte ranges that different lanes access are disjoint under every physical memory layout. -/
theorem compileSbpf_lane_isolation {pol : SimtStepPolicy} {tr : List Emit} {s' : State 32}
    (he : Exec pol env (compileSbpfWave32 p) (initState p g c) tr s') (L : Memory.Layout) :
    ∀ e ∈ toGraph tr, ∀ f ∈ toGraph tr, e.thread ≠ f.thread → e.overlaps L f = false := by
  have own : ∀ e ∈ toGraph tr, ∃ u : Fin 32, e.thread = env.tid u ∧ OwnEvent (owns p g u) e.kind := by
    intro e he'
    simp only [toGraph, List.mem_toArray, List.mem_map] at he'
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := he'
    exact compileSbpf_own h hc hm he x (by
      have := List.mem_map_of_mem (f := Prod.fst) hx
      rwa [List.zipIdx_map_fst] at this)
  intro e he1 f hf hne
  obtain ⟨u, hu, ou⟩ := own e he1
  obtain ⟨v, hv, ov⟩ := own f hf
  have huv : u ≠ v := by rintro rfl; exact hne (hu.trans hv.symm)
  have acc : ∀ {w : Fin 32} {e : MemEvent}, OwnEvent (owns p g w) e.kind → e.isAccess = true →
      ∃ i, owns p g w i = true ∧ e.loc = ⟨.storageBuffer, 0, 8 * i⟩ ∧ e.width = 8 := by
    intro w e o ha
    unfold MemEvent.isAccess MemEvent.isR MemEvent.isW at ha
    unfold MemEvent.loc MemEvent.width
    cases hk : e.kind <;> rw [hk] at o ha <;> simp at ha ⊢ <;>
      · obtain ⟨i, h1, h2, h3⟩ := o
        exact ⟨i, h1, h2, h3⟩
  refine Classical.byContradiction fun ho => ?_
  simp only [Bool.not_eq_false, MemEvent.overlaps, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, -⟩, -⟩, a3⟩, a4⟩, -⟩, -⟩ := ho
  obtain ⟨i, hi, li, wi⟩ := acc ou a1
  obtain ⟨j, hj, lj, wj⟩ := acc ov a2
  simp only [MemEvent.base, li, lj, wi, wj] at a3 a4
  have : i = j := by cases hL : L Core.StorageClass.storageBuffer 0 <;> simp [hL] at a3 a4 <;> omega
  subst this
  rw [lanes_disjoint p g u v i huv hi] at hj; cases hj

/-- Executions have no data race: `ex` is any candidate execution of the Vulkan memory model with the
events of the run, in which each access uses the one reference to the buffer. -/
theorem compileSbpf_raceFree {pol : SimtStepPolicy} {tr : List Emit} {s' : State 32}
    (he : Exec pol env (compileSbpfWave32 p) (initState p g c) tr s') {ex : Memory.Exec}
    (hev : ex.events = toGraph tr) (hwf : ex.WellFormed) (href : ∀ i j, ex.sloc i j → ex.sref i j) :
    Memory.VulkanRaceFree ex := by
  rintro i j ⟨hs, ⟨-, hne⟩, hnl⟩
  have hrw := Memory.Exec.sloc_rw hs
  have mem : ∀ {k}, k < ex.size → ex.ev k ∈ toGraph tr := by
    intro k hk
    have hk' : k < ex.events.size := hk
    rw [← hev]
    simp [Memory.Exec.ev, Array.getD, hk']
  have ht : (ex.ev i).thread = (ex.ev j).thread := by
    refine Classical.byContradiction fun ht => ?_
    have := compileSbpf_lane_isolation h hc hm he ex.layout _ (mem hrw.1.1) _ (mem hrw.2.1) ht
    exact absurd (hs.2.2 : (ex.ev i).overlaps ex.layout (ex.ev j) = true) (by
      show ¬ (ex.ev i).overlaps ex.layout (ex.ev j) = true
      rw [this]; decide)
  apply hnl
  rcases Memory.Exec.po_total hwf (Memory.Exec.sthd_iff.2 ⟨hrw.1.1, hrw.2.1, ht⟩) hne with hp | hp
  · exact .inl (Memory.Exec.locord_sameThread hs (href i j hs) hp)
  · exact .inr (Memory.Exec.locord_sameThread (Memory.Exec.sloc_symm hs)
      (href j i (Memory.Exec.sloc_symm hs)) hp)

end

/-- The layout on its own: words of different lanes are disjoint 8-byte ranges. -/
theorem compileSbpf_layout_disjoint (p : SbpfCfgProg) (g : Nat) {u v : Nat} (hu : u < 32) (hv : v < 32)
    (h : u ≠ v) (k k' : Nat) :
    8 * slot p g u k + 8 ≤ 8 * slot p g v k' ∨ 8 * slot p g v k' + 8 ≤ 8 * slot p g u k := by
  simp only [slot]; omega

#leanspv_verify_axioms compileSbpf_structured
#leanspv_verify_axioms compileSbpf_safe_sso
#leanspv_verify_axioms compileSbpf_safe_all_policies
#leanspv_verify_axioms compileSbpf_refines_sbpf
#leanspv_verify_axioms compileSbpf_completes
#leanspv_verify_axioms compileSbpf_lane_isolation
#leanspv_verify_axioms compileSbpf_raceFree
#leanspv_verify_axioms compileSbpf_layout_disjoint

end LeanSpv.Sbpf
