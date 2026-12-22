import LeanSpv.Sbpf.Lower
import LeanSpv.Emit.EmitLiftSound

/-!
# sBPF to SPIR-V binaries (`LeanSpv.Sbpf.Emit`)

`compileSbpfWave32` makes a SIMT-Step program; here it becomes a SPIR-V module, which `emitSimtChecked` reads back
before it is returned. `LeanSpv.Sbpf.BinarySound` says what the bytes do.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core LeanSpv.Emit LeanSpv.Binary

/-- The compute shader of a program: binding 0 is the array of records, one workgroup is 32 lanes. -/
def compileSbpfToSpv (p : SbpfCfgProg) (opts : Options := {}) : Except EmitError RawModule :=
  emitSimtChecked (sbpfInterface p) (compileSbpfWave32 p) opts

/-- Its bytes, little endian. -/
def compileSbpfBytes (p : SbpfCfgProg) (opts : Options := {}) : Except EmitError ByteArray :=
  emitSimtBytes (sbpfInterface p) (compileSbpfWave32 p) opts

end LeanSpv.Sbpf
