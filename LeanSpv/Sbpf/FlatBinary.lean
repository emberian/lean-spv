import LeanSpv.Sbpf.InlineSound
import LeanSpv.Sbpf.Size
import LeanSpv.Sbpf.BinarySound

/-!
# From flat sBPF to the bytes of a Vulkan shader (`LeanSpv.Sbpf.FlatBinary`)

`compileFlatSbpfBytes` compiles any flat program, with arbitrary jumps, calls and accesses of 1, 2, 4 and 8 bytes, whose
copies fit (`FlatSbpfProg.Fits`). `compileFlatSbpfBytes_vulkan_refines_flat` is `compileSbpfBytes_vulkan_refines_sbpf`
with the flat machine as its specification.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core LeanSpv.Emit LeanSpv.Binary LeanSpv.Simt LeanSpv.Vulkan LeanSpv.Verify

/-- The program without calls, with structured control flow. -/
def FlatSbpfProg.structured (p : FlatSbpfProg) : SbpfCfgProg := structurizeSbpf p.inline

/-- The compute shader of a flat program. A program that fits can still be refused: if its module would have more ids than
SPIR-V allows (`BuildError.tooManyIds`), or if the module fails the check of `emitSimtBytes`. -/
def compileFlatSbpfBytes (p : FlatSbpfProg) (opts : Options := {}) : Except EmitError ByteArray :=
  if p.Fits then compileSbpfBytes p.structured opts else .error .tooLarge

/-- A program that fits meets every condition on its size: ids and the indices of a workgroup's records are below
`2 ^ 32`. -/
theorem FlatSbpfProg.structured_runnable {p : FlatSbpfProg} (hv : p.Verified) (hf : p.Fits) :
    idBound p.structured ≤ 2 ^ 32 ∧ p.structured.fields * 32 < 2 ^ 32 ∧ p.structured.Runnable := by
  refine runnable_of_bounds (fun i hi => ?_) (fun pc t is h => (inline_user hv h).2 t is rfl) ?_ hf.mem
  · obtain ⟨j, hj⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hi)
    exact (inline_user hv hj).1
  · rw [inline_size]; exact hf.code

/-- What the host finds in the record of a lane whose flat run ends in `s`: the status, and unless the lane ran out of
units, `r0` to `r10`, the units left and the memory window. -/
structure FinalRecord (out : Nat → BitVec 64) (memWords : Nat) (s : SbpfState) : Prop where
  status : out statusField = s.status
  regs   : s.status ≠ Status.outOfCu → ∀ r : Fin 11, out r = s.regs r.castSucc
  cu     : s.status ≠ Status.outOfCu → out cuField = s.cu
  mem    : s.status ≠ Status.outOfCu → ∀ i, i < memWords → out (memField + i) = s.mem i

/-- **The bytes of a compiled flat sBPF program compute what the sBPF machine computes, on Vulkan**, for every verified
program: jumps may be forward, backward, across, or into the middle of a loop, and functions may call each other and
themselves.

The bytes decode to a valid Vulkan module with structured control flow. In every dispatch, for any number of workgroups,
any subgroup size, any SIMT-Step policy and any consistent execution, of which there always is one, there is no
undefined behaviour and no data race, and the record of each lane describes the final state of the flat run. -/
theorem compileFlatSbpfBytes_vulkan_refines_flat {p : FlatSbpfProg} (hv : p.Verified) {opts : Options}
    {bs : ByteArray} (h : compileFlatSbpfBytes p opts = .ok bs) :
    ∃ m v k, decodeBytes bs = .ok (.little, m) ∧ validateVulkan m = .ok v ∧ ValidVulkanView m v ∧
      (∀ f ∈ v.functions, f.blocks ≠ [] → Cfg.StructurallyValid (Cfg.ofFunction f) ∧ Lift.SsaValid v f) ∧ Lift.lift v = .ok k ∧
      ∀ (numWg n : Nat) (inputs : Nat → Nat → SbpfInit) (c : Cells), 0 < n → Loads p.structured numWg inputs c →
        let D := rowDispatch k numWg n c
        (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
        (∀ pol, ∃ R ex, VulkanDispatchExec pol D R ex) ∧
        ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex →
          Memory.VulkanRaceFree ex ∧ ¬ Memory.HasDataRace ex ∧
          ∀ w, w < numWg → ∀ u, u < 32 →
            FinalRecord (fun j => (R.out (wordLoc (slot p.structured w u j))).toBitVec) p.memWords (p.eval (inputs w u)) := by
  unfold compileFlatSbpfBytes at h
  split at h
  case isFalse => cases h
  rename_i hf
  obtain ⟨hids, hwin, hrun⟩ := FlatSbpfProg.structured_runnable hv hf
  have hu : ∀ i ∈ p.inline.code.toList, i.user = true := fun i hi => by
    obtain ⟨j, hj⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hi)
    exact (FlatSbpfProg.inline_user hv hj).1
  have hsize : p.inline.code.size < 2 ^ 31 := by
    have := hf.code
    rw [FlatSbpfProg.inline_size]; simp only [FlatSbpfProg.maxCode] at this; omega
  obtain ⟨m, v, k, h1, h2, h3, h4, h5, -, h6⟩ := compileSbpfBytes_vulkan_refines_sbpf hrun h
  refine ⟨m, v, k, h1, h2, h3, h4, h5, fun numWg n inputs c hn hi => ⟨(h6 numWg n inputs c hn hi).1, (h6 numWg n inputs c hn hi).2.1, fun hex => ?_⟩⟩
  obtain ⟨r1, r2, r3, -⟩ := (h6 numWg n inputs c hn hi).2.2 hex
  refine ⟨r1, r2, fun w hw u hu' => ?_⟩
  have hc := FlatSbpfProg.inline_refines hv hf (inputs w u)
  have ha : Agree (p.inline.eval (inputs w u)) (eval p.structured (inputs w u)) := structurize_refines hu hsize hids hwin (inputs w u)
  have hfields : p.structured.fields = memField + (p.memWords + p.inline.spillWords) := rfl
  have get := fun j hj => r3 w hw u hu' j hj
  have hst : ∀ {P : Prop}, ((p.inline.eval (inputs w u)).status ≠ Status.outOfCu → P) → (p.eval (inputs w u)).status ≠ Status.outOfCu → P :=
    fun h hs => h (hc.status ▸ hs)
  refine ⟨?_, hst fun hs r => ?_, hst fun hs => ?_, hst fun hs i hi => ?_⟩
  · rw [get _ (by rw [hfields]; exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)), field_statusField, ← ha.status, hc.status]
  · have hr : r.val < 12 := by omega
    have := field_reg (eval p.structured (inputs w u)) r.castSucc
    rw [get _ (by rw [hfields]; exact Nat.lt_of_lt_of_le (show r.val < 14 by omega) (Nat.le_add_right _ _)), ← hc.regs]
    refine this.trans ((ha.rest hs).regs _ ?_).symm
    intro e
    have := congrArg Fin.val e
    simp [scratch] at this; omega
  · rw [get _ (by rw [hfields]; exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)), field_cuField, ← (ha.rest hs).cu, hc.cu]
  · rw [get _ (by rw [hfields]; omega), field_mem, ← (ha.rest hs).mem, hc.mem i hi]

#leanspv_verify_axioms FlatSbpfProg.structured_runnable
/-- **Dispatches of the compiled bytes have executions**, for every number of workgroups, subgroup size, input and
SIMT-Step policy. -/
theorem compileFlatSbpfBytes_inhabited {p : FlatSbpfProg} (hv : p.Verified) {opts : Options} {bs : ByteArray}
    (h : compileFlatSbpfBytes p opts = .ok bs) :
    ∃ m v k, decodeBytes bs = .ok (.little, m) ∧ validateVulkan m = .ok v ∧ Lift.lift v = .ok k ∧
      ∀ (numWg n : Nat) (inputs : Nat → Nat → SbpfInit) (c : Cells), 0 < n → Loads p.structured numWg inputs c →
        ∀ pol, ∃ R ex, VulkanDispatchExec pol (rowDispatch k numWg n c) R ex :=
  let ⟨m, v, k, h1, h2, _, _, h4, h5⟩ := compileFlatSbpfBytes_vulkan_refines_flat hv h
  ⟨m, v, k, h1, h2, h4, fun numWg n inputs c hn hi => (h5 numWg n inputs c hn hi).2.1⟩

#leanspv_verify_axioms compileFlatSbpfBytes_vulkan_refines_flat
#leanspv_verify_axioms compileFlatSbpfBytes_inhabited

end LeanSpv.Sbpf
