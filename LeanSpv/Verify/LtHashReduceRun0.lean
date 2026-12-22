import LeanSpv.Verify.LtHashReduceLanes

/-! # Lanes 0 to 15 of subgroup 0 (`LeanSpv.Verify.LtHashReduceRun0`) -/

namespace LeanSpv.Verify.LtHashReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxHeartbeats 2000000 in
theorem run_0_low {t : Nat} (h1 : 0 ≤ t) (h2 : t < 16) : Runs 0 t :=
  runs_of_table (a := 0) (n := 16) (fun o => by kernel_rfl) h1 h2

end LeanSpv.Verify.LtHashReduce
