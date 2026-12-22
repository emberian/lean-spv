import LeanSpv.Sbpf.Lower
import LeanSpv.Emit.Kernel

/-!
# sBPF to SPIR-V binaries (`LeanSpv.Sbpf.Emit`)

`compileSbpfWave32` and its proofs are about SIMT-Step programs. Here its output is written as a
module. That the binary has the meaning of the SIMT-Step program is tested, not proved: against
`spirv-val`, and by running it on Vulkan drivers (`tests/test_emit_sbpf.py`).
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core LeanSpv.Emit LeanSpv.Binary

/-- The compute shader of a program: binding 0 is the array of records, one workgroup is 32 lanes. -/
def compileSbpfToSpv (p : SbpfCfgProg) (opts : Options := {}) : Except EmitError RawModule :=
  emitSimtProg (sbpfInterface p) (compileSbpfWave32 p) opts

def compileSbpfToSpvBytes (p : SbpfCfgProg) (opts : Options := {}) : Except EmitError ByteArray :=
  (compileSbpfToSpv p opts).map (encodeBytes .little)

/-- The bytes decode to a well-formed module. -/
theorem compileSbpfToSpvBytes_decodes {p : SbpfCfgProg} {opts : Options} {bs : ByteArray}
    (h : compileSbpfToSpvBytes p opts = .ok bs) :
    ∃ m, compileSbpfToSpv p opts = .ok m ∧ decodeBytes bs = .ok (.little, m) ∧ RawModuleWf m := by
  unfold compileSbpfToSpvBytes at h
  cases hm : compileSbpfToSpv p opts with
  | error e => rw [hm] at h; cases h
  | ok m =>
    rw [hm] at h
    cases h
    have := emitSimtProg_valid hm
    exact ⟨m, rfl, this.2.1 _, this.1⟩

#leanspv_verify_axioms compileSbpfToSpvBytes_decodes

end LeanSpv.Sbpf
