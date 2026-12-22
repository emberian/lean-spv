import LeanSpv.Verify.Validated
import LeanSpv.Verify.Gf2_64ClmulBinary

/-! # `Gf2_64Clmul` passes the complete validator (`LeanSpv.Verify.Gf2_64ClmulValidated`) -/

namespace LeanSpv.Verify.Gf2_64Clmul

set_option maxRecDepth 1000000 in
/-- The binary satisfies every rule of `ValidVulkanComplete`. -/
theorem validated : Validates words := .of_list (by decide +kernel)

#leanspv_verify_axioms validated

end LeanSpv.Verify.Gf2_64Clmul
