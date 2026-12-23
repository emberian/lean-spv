import LeanSpv.Verify.SubgroupReduce

/-!
# An execution of the Wave32 reduction (`LeanSpv.Verify.SubgroupReduceExec`)

`SubgroupReduce.inhabited` and `SubgroupReduce.correct` on the inputs 1, …, 64: under every subgroup model there is a
consistent execution, and the host reads 2080.
-/

namespace LeanSpv.Verify.SubgroupReduce.Example

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-- Inputs 1, …, 64. -/
def x (i : Fin 64) : UInt32 := .ofNat (i.val + 1)

/-- **The dispatch has an execution, and it computes 1 + 2 + … + 64.** -/
theorem exec (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol (dispatch x) R ex ∧ R.out sumAt = 2080 :=
  let ⟨R, ex, he⟩ := inhabited x pol
  ⟨R, ex, he, (correct he).trans (by decide +kernel)⟩

#leanspv_verify_axioms exec

end LeanSpv.Verify.SubgroupReduce.Example
