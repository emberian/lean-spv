import LeanSpv.Simt.SimtStep

/-!
# The interface of a compute shader (`LeanSpv.Simt.Interface`)

SIMT-Step programs find constants, built-ins and buffer pointers preloaded in the register file. An
`Interface` says which `<id>` holds what. `Interface.regs` is the register file a lane starts with,
and `LeanSpv.Emit` reads the same value to declare the constants, built-in variables and descriptors
of the binary module.
-/

namespace LeanSpv.Simt

open LeanSpv.Core

/-- 32-bit built-in inputs. -/
inductive Builtin where
  | localInvocationIndex
  | globalInvocationIdX
  | workgroupIdX
  | subgroupInvocationId
  | subgroupSize
  deriving DecidableEq, Repr, Inhabited

inductive Preload where
  | const (c : Scalar)
  | builtin (b : Builtin)
  /-- The runtime array behind storage-buffer binding `binding` of descriptor set 0. -/
  | buffer (binding : Nat) (ty : ElemTy)
  /-- A `Workgroup` array of `count` elements; `binding` only distinguishes such arrays. -/
  | shared (binding : Nat) (ty : ElemTy) (count : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Interface where
  localSize : Nat × Nat × Nat := (32, 1, 1)
  preloads  : List (Id × Preload)
  deriving DecidableEq, Repr, Inhabited

def Preload.value (b : Builtin → BitVec 32) : Preload → Value
  | .const c => .scalar c
  | .builtin i => .scalar (.u32 (b i))
  | .buffer n ty => .scalar (.ptr ⟨.storageBuffer, n, 0, ty⟩)
  | .shared n ty _ => .scalar (.ptr ⟨.workgroup, n, 0, ty⟩)

/-- The initial register file of a lane whose built-ins are `b`. -/
def Interface.regs (i : Interface) (b : Builtin → BitVec 32) : List (Id × Value) :=
  i.preloads.map fun (id, p) => (id, p.value b)

end LeanSpv.Simt
