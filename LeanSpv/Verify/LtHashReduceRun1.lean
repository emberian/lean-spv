import LeanSpv.Verify.LtHashReduceLanes

/-! # Lanes 16 to 31 of subgroup 0 (`LeanSpv.Verify.LtHashReduceRun1`) -/

namespace LeanSpv.Verify.LtHashReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxHeartbeats 2000000 in
theorem run_0_high {t : Nat} (h1 : 16 ≤ t) (h2 : t < 32) : Runs 0 t :=
  runs_of_table (a := 16) (n := 16) (fun o => by kernel_rfl) h1 h2

end LeanSpv.Verify.LtHashReduce
