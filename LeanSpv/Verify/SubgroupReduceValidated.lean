import LeanSpv.Verify.Validated
import LeanSpv.Verify.SubgroupReduceBinary

/-! # `SubgroupReduce` passes the complete validator (`LeanSpv.Verify.SubgroupReduceValidated`) -/

namespace LeanSpv.Verify.SubgroupReduce

set_option maxRecDepth 1000000 in
/-- The binary satisfies every rule of `ValidVulkanComplete`. -/
theorem validated : Validates words := .of_list (by decide +kernel)

#leanspv_verify_axioms validated

end LeanSpv.Verify.SubgroupReduce
