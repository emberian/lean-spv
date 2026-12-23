import LeanSpv.Verify.SubgroupReduce
import LeanSpv.Verify.LtHashReduce
import LeanSpv.Verify.FissionScan
import LeanSpv.Verify.Gf2_64Clmul
import LeanSpv.Verify.Blake3Compress
import LeanSpv.Verify.SubgroupReduceValidated
import LeanSpv.Verify.LtHashReduceValidated
import LeanSpv.Verify.FissionScanValidated
import LeanSpv.Verify.Gf2_64ClmulValidated
import LeanSpv.Verify.Blake3CompressValidated
import LeanSpv.Verify.KernelTeeth
import LeanSpv.Verify.FissionScanTeeth

/-!
# Compute kernels verified as binaries (`LeanSpv.Verify.VerifiedKernels`)

What is proved of each `.spv` file, in one statement: the words pass the complete validator, their entry
point is the program the theorem runs, no execution is undefined under any subgroup model, no consistent execution has a data
race, and the host reads the specified result. The `_inhabited` theorems say that there are such executions.
`LeanSpv.Verify.KernelTeeth` and `LeanSpv.Verify.FissionScanTeeth` have the
opposite for binaries that lack a barrier or its semantics, or use a barrier or a shuffle in divergent control flow.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-- **`tests/fixtures/subgroup_reduce.spv` adds up 64 words** with two Wave32 reductions and shared memory. -/
theorem subgroupReduce_verified (x : Fin 64 → UInt32) :
    Validates SubgroupReduce.words ∧ CompilesTo SubgroupReduce.words SubgroupReduce.entry ∧
    (SubgroupReduce.dispatch x).prog = SubgroupReduce.entry.prog ∧
    (∀ pol (w : Fin 1) (g : Fin 2), Safe pol ((SubgroupReduce.dispatch x).env w g) (SubgroupReduce.dispatch x).prog
      ((SubgroupReduce.dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (SubgroupReduce.dispatch x).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (SubgroupReduce.dispatch x) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        R.out SubgroupReduce.sumAt = ((List.finRange 64).map x).sum.toUInt64 :=
  ⟨SubgroupReduce.validated, SubgroupReduce.binary, rfl, (SubgroupReduce.sound x).1, fun he =>
    ⟨((SubgroupReduce.sound x).2 he).1, ((SubgroupReduce.sound x).2 he).2, SubgroupReduce.correct he⟩⟩

/-- **`tests/fixtures/lthash_reduce.spv` adds up four partial hashes** of 256 integers modulo `2^16`. -/
theorem lthashReduce_verified (x : Fin 512 → UInt32) :
    Validates LtHashReduce.words ∧ CompilesTo LtHashReduce.words LtHashReduce.entry ∧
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
  ⟨LtHashReduce.validated, LtHashReduce.binary, rfl, (LtHashReduce.sound x).1, fun he =>
    ⟨((LtHashReduce.sound x).2 he).1, ((LtHashReduce.sound x).2 he).2, LtHashReduce.correct he⟩⟩

/-- **`tests/fixtures/fission_scan.spv` gives each of 128 transactions the accumulator it starts from**: `min (start + the
fees before it) cap` in 32-bit arithmetic, and what processing them in order gives if the sum fits 32 bits. -/
theorem fissionScan_verified (start cap : UInt32) (fee : Fin 128 → UInt32) :
    Validates FissionScan.words ∧ CompilesTo FissionScan.words FissionScan.entry ∧
    (FissionScan.dispatch start cap fee).prog = FissionScan.entry.prog ∧
    (∀ pol (w : Fin 1) (g : Fin 4), Safe pol ((FissionScan.dispatch start cap fee).env w g)
      (FissionScan.dispatch start cap fee).prog ((FissionScan.dispatch start cap fee).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (FissionScan.dispatch start cap fee).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (FissionScan.dispatch start cap fee) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        ∀ i : Fin 128, R.out (FissionScan.outAt i) =
            word (FissionScan.umin (start.toBitVec + FissionScan.feesBefore fee i) cap.toBitVec) ∧
          (start.toNat + (FissionScan.feeList fee i).sum < 2 ^ 32 → (R.out (FissionScan.outAt i)).toNat =
            (FissionScan.feeList fee i).foldl (FissionScan.pay cap.toNat) (min start.toNat cap.toNat)) :=
  ⟨FissionScan.validated, FissionScan.binary, rfl, (FissionScan.sound start cap fee).1, fun he =>
    ⟨((FissionScan.sound start cap fee).2 he).1, ((FissionScan.sound start cap fee).2 he).2, fun i =>
      ⟨FissionScan.correct he i, FissionScan.correct_sequential he i⟩⟩⟩

/-- **`tests/fixtures/gf2_64_butterfly.spv` computes 32 butterflies over GF(2^64)**: the pair `(e, o)` becomes
`(e + w o, e + w o + o)`. `Gf2_64.gfMul_unique` characterizes the product. -/
theorem gf2_64Butterfly_verified (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) :
    Validates Gf2_64Clmul.words ∧ CompilesTo Gf2_64Clmul.words Gf2_64Clmul.entry ∧
    (Gf2_64Clmul.dispatch tw x).prog = Gf2_64Clmul.entry.prog ∧
    (∀ pol (w g : Fin 1), Safe pol ((Gf2_64Clmul.dispatch tw x).env w g) (Gf2_64Clmul.dispatch tw x).prog
      ((Gf2_64Clmul.dispatch tw x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (Gf2_64Clmul.dispatch tw x).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (Gf2_64Clmul.dispatch tw x) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        ∀ t : Fin 32, let e := x ⟨2 * t, by omega⟩; let o := x ⟨2 * t + 1, by omega⟩
          R.out (Gf2_64Clmul.dataAt (2 * t)) = ⟨e ^^^ Gf2_64.gfMul (tw t) o⟩ ∧
          R.out (Gf2_64Clmul.dataAt (2 * t + 1)) = ⟨e ^^^ Gf2_64.gfMul (tw t) o ^^^ o⟩ :=
  ⟨Gf2_64Clmul.validated, Gf2_64Clmul.binary, rfl, (Gf2_64Clmul.sound tw x).1, fun he =>
    ⟨((Gf2_64Clmul.sound tw x).2 he).1, ((Gf2_64Clmul.sound tw x).2 he).2, Gf2_64Clmul.correct he⟩⟩

/-- **`tests/fixtures/blake3_compress.spv` is the BLAKE3 compression function**, on 32 inputs at once. -/
theorem blake3Compress_verified (x : Fin 896 → UInt32) :
    Validates Blake3Compress.words ∧ CompilesTo Blake3Compress.words Blake3Compress.entry ∧
    (Blake3Compress.dispatch x).prog = Blake3Compress.entry.prog ∧
    (∀ pol (w g : Fin 1), Safe pol ((Blake3Compress.dispatch x).env w g) (Blake3Compress.dispatch x).prog
      ((Blake3Compress.dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (Blake3Compress.dispatch x).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (Blake3Compress.dispatch x) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        ∀ (t : Fin 32) (n : Fin 16), R.out (Blake3Compress.outAt (16 * t + n)) = word (Blake3.word (Blake3.compress
          (Blake3Compress.cvIn x t) (Blake3Compress.blockIn x t) (Blake3Compress.field x t 24) (Blake3Compress.field x t 25)
          (Blake3Compress.field x t 26) (Blake3Compress.field x t 27)) n) :=
  ⟨Blake3Compress.validated, Blake3Compress.binary, rfl, (Blake3Compress.sound x).1, fun he =>
    ⟨((Blake3Compress.sound x).2 he).1, ((Blake3Compress.sound x).2 he).2, Blake3Compress.correct he⟩⟩

/-! ## None of this is vacuous

Each dispatch has a consistent execution, for all inputs and under every subgroup model (`Certified.inhabited`). -/

theorem subgroupReduce_inhabited (x : Fin 64 → UInt32) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (SubgroupReduce.dispatch x) R ex := SubgroupReduce.inhabited x pol

theorem lthashReduce_inhabited (x : Fin 512 → UInt32) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (LtHashReduce.dispatch x) R ex := LtHashReduce.inhabited x pol

theorem fissionScan_inhabited (start cap : UInt32) (fee : Fin 128 → UInt32) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (FissionScan.dispatch start cap fee) R ex := FissionScan.inhabited start cap fee pol

theorem gf2_64Butterfly_inhabited (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (Gf2_64Clmul.dispatch tw x) R ex := Gf2_64Clmul.inhabited tw x pol

theorem blake3Compress_inhabited (x : Fin 896 → UInt32) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (Blake3Compress.dispatch x) R ex := Blake3Compress.inhabited x pol

#leanspv_verify_axioms subgroupReduce_verified
#leanspv_verify_axioms lthashReduce_verified
#leanspv_verify_axioms fissionScan_verified
#leanspv_verify_axioms gf2_64Butterfly_verified
#leanspv_verify_axioms blake3Compress_verified
#leanspv_verify_axioms subgroupReduce_inhabited
#leanspv_verify_axioms lthashReduce_inhabited
#leanspv_verify_axioms fissionScan_inhabited
#leanspv_verify_axioms gf2_64Butterfly_inhabited
#leanspv_verify_axioms blake3Compress_inhabited

end LeanSpv.Verify
