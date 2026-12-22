import LeanSpv.Verify.LtHashReduceLanes

/-! # The lanes of subgroups 1 to 3 (`LeanSpv.Verify.LtHashReduceRun2`) -/

namespace LeanSpv.Verify.LtHashReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

set_option maxHeartbeats 2000000 in
theorem run_1 {t : Nat} (h1 : 0 ≤ t) (h2 : t < 32) : Runs 1 t :=
  runs_of_table (a := 0) (n := 32) (fun o => by kernel_rfl) h1 h2

set_option maxHeartbeats 2000000 in
theorem run_2 {t : Nat} (h1 : 0 ≤ t) (h2 : t < 32) : Runs 2 t :=
  runs_of_table (a := 0) (n := 32) (fun o => by kernel_rfl) h1 h2

set_option maxHeartbeats 2000000 in
theorem run_3 {t : Nat} (h1 : 0 ≤ t) (h2 : t < 32) : Runs 3 t :=
  runs_of_table (a := 0) (n := 32) (fun o => by kernel_rfl) h1 h2

end LeanSpv.Verify.LtHashReduce
