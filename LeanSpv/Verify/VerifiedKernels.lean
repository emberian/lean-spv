import LeanSpv.Verify.SubgroupReduce
import LeanSpv.Verify.LtHashReduce
import LeanSpv.Verify.KernelTeeth

/-!
# Compute kernels verified as binaries (`LeanSpv.Verify.VerifiedKernels`)

What is proved of each `.spv` file, in one statement: the words are a valid Vulkan module whose entry point is the
program the theorem runs, no execution is undefined under any subgroup model, no consistent execution has a data
race, and the host reads the specified result. `LeanSpv.Verify.KernelTeeth` has the opposite for three binaries that
lack a barrier, or use one or a shuffle in divergent control flow.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-- **`tests/fixtures/subgroup_reduce.spv` adds up 64 words** with two Wave32 reductions and shared memory. -/
theorem subgroupReduce_verified (x : Fin 64 → UInt32) :
    CompilesTo SubgroupReduce.words SubgroupReduce.entry ∧
    (SubgroupReduce.dispatch x).prog = SubgroupReduce.entry.prog ∧
    (∀ pol (w : Fin 1) (g : Fin 2), Safe pol ((SubgroupReduce.dispatch x).env w g) (SubgroupReduce.dispatch x).prog
      ((SubgroupReduce.dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (SubgroupReduce.dispatch x).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (SubgroupReduce.dispatch x) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        R.out SubgroupReduce.sumAt = ((List.finRange 64).map x).sum.toUInt64 :=
  ⟨SubgroupReduce.binary, rfl, (SubgroupReduce.sound x).1, fun he =>
    ⟨((SubgroupReduce.sound x).2 he).1, ((SubgroupReduce.sound x).2 he).2, SubgroupReduce.correct he⟩⟩

/-- **`tests/fixtures/lthash_reduce.spv` adds up four partial hashes** of 256 integers modulo `2^16`. -/
theorem lthashReduce_verified (x : Fin 512 → UInt32) :
    CompilesTo LtHashReduce.words LtHashReduce.entry ∧
    (LtHashReduce.dispatch x).prog = LtHashReduce.entry.prog ∧
    (∀ pol (w : Fin 1) (g : Fin 4), Safe pol ((LtHashReduce.dispatch x).env w g) (LtHashReduce.dispatch x).prog
      ((LtHashReduce.dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (LtHashReduce.dispatch x).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (LtHashReduce.dispatch x) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        ∀ n : Fin 128, ∃ v, R.out (LtHashReduce.outAt n) = word v ∧
          LtHashReduce.low v = LtHashReduce.low (LtHashReduce.partialHash x 0 n) +
            LtHashReduce.low (LtHashReduce.partialHash x 1 n) + LtHashReduce.low (LtHashReduce.partialHash x 2 n) +
            LtHashReduce.low (LtHashReduce.partialHash x 3 n) ∧
          LtHashReduce.high v = LtHashReduce.high (LtHashReduce.partialHash x 0 n) +
            LtHashReduce.high (LtHashReduce.partialHash x 1 n) + LtHashReduce.high (LtHashReduce.partialHash x 2 n) +
            LtHashReduce.high (LtHashReduce.partialHash x 3 n) :=
  ⟨LtHashReduce.binary, rfl, (LtHashReduce.sound x).1, fun he =>
    ⟨((LtHashReduce.sound x).2 he).1, ((LtHashReduce.sound x).2 he).2, LtHashReduce.correct he⟩⟩

#leanspv_verify_axioms subgroupReduce_verified
#leanspv_verify_axioms lthashReduce_verified

end LeanSpv.Verify
