import LeanSpv.Verify.Validated
import LeanSpv.Verify.Blake3CompressBinary

/-! # `Blake3Compress` passes the complete validator (`LeanSpv.Verify.Blake3CompressValidated`) -/

namespace LeanSpv.Verify.Blake3Compress

set_option maxRecDepth 1000000 in
/-- The binary satisfies every rule of `ValidVulkanComplete`. -/
theorem validated : Validates words := .of_list (by decide +kernel)

#leanspv_verify_axioms validated

end LeanSpv.Verify.Blake3Compress
