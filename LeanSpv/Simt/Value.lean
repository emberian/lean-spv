import LeanSpv.Core.Types
import LeanSpv.Core.AxiomGate

/-!
# Values, pointers, buffers and undefined behaviour (`LeanSpv.Simt.Value`)

Evaluation returns `Res α`: `.ok a`, or `.ub reason`. There are no default results: a division by
zero, an over-wide shift, an out-of-bounds or uninitialized access and a consumed poison value are
all `.ub`, and `.ub` ends the execution. A proof that no execution reaches `.ub` is therefore a proof
of the absence of every behaviour listed in `UbReason`.

SPIR-V distinguishes "behavior is undefined" (`OpUDiv` by zero) from "the resulting value is
undefined" (`OpShiftLeftLogical` by too much, `OpGroupNonUniformShuffle` from an inactive
invocation). Undefined *values* are `Scalar.poison`: copying one is allowed, consuming one (as an
operand of arithmetic, an address, a stored value or a branch condition) is `.ub taintedPoison`.
Over-wide shifts are reported at the shift itself.
-/

namespace LeanSpv.Simt

open LeanSpv.Core

/-- Why an execution has undefined behaviour. -/
inductive UbReason where
  | divByZero
  /-- `OpSDiv` / `OpSRem` of the minimum value by `-1`. -/
  | signedOverflow
  | shiftOutOfRange
  | outOfBoundsAccess
  | misalignedAccess
  | uninitializedRead
  /-- An undefined value was consumed. -/
  | taintedPoison
  /-- `OpUnreachable` was executed. -/
  | unreachable
  /-- An operand has the wrong type or is not defined; excluded by SPIR-V validation. -/
  | illTyped
  deriving DecidableEq, Repr, Inhabited

/-- A result or undefined behaviour. -/
inductive Res (α : Type) where
  | ok (a : α)
  | ub (r : UbReason)
  deriving DecidableEq, Repr

namespace Res

@[inline] def bind {α β : Type} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .ub r, _ => .ub r

instance : Monad Res where
  pure := .ok
  bind := bind

@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : Res α) = .ok a := rfl
@[simp] theorem ok_bind {α β : Type} (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl
@[simp] theorem ub_bind {α β : Type} (r : UbReason) (f : α → Res β) :
    (Res.ub r >>= f) = .ub r := rfl
@[simp] theorem map_ok {α β : Type} (a : α) (f : α → β) : (f <$> Res.ok a) = .ok (f a) := rfl

def ofOption {α : Type} (r : UbReason) : Option α → Res α
  | some a => .ok a
  | none => .ub r

@[simp] theorem ofOption_some {α : Type} (r : UbReason) (a : α) : ofOption r (some a) = .ok a := rfl

def ub? {α : Type} : Res α → Option UbReason
  | .ok _ => none
  | .ub r => some r

@[simp] theorem ub?_ok {α : Type} (a : α) : (Res.ok a).ub? = none := rfl
@[simp] theorem ub?_ub {α : Type} (r : UbReason) : (Res.ub r : Res α).ub? = some r := rfl

end Res

/-- Element types of the memory model: 32- and 64-bit integers. -/
inductive ElemTy where
  | u32
  | u64
  deriving DecidableEq, Repr, Inhabited

/-- Size (and array stride) in bytes. -/
def ElemTy.bytes : ElemTy → Nat
  | .u32 => 4
  | .u64 => 8

/-- A typed pointer: the variable (storage class and binding) and a byte offset into it. Offsets are
natural numbers, so address arithmetic cannot wrap; an offset past the end is caught at the access. -/
structure Ptr where
  sc      : StorageClass
  binding : Nat
  offset  : Nat := 0
  ty      : ElemTy
  deriving DecidableEq, Repr, Inhabited

inductive Scalar where
  | bool (b : Bool)
  | u32 (v : BitVec 32)
  | u64 (v : BitVec 64)
  | ptr (p : Ptr)
  /-- An undefined value (`OpUndef`, or a result SPIR-V leaves undefined). -/
  | poison
  deriving DecidableEq, Repr, Inhabited

/-- Scalars, and composites of scalars: vectors (`uvec2`, `uvec4`) and the two-member structure that
`OpUMulExtended` returns. -/
inductive Value where
  | scalar (s : Scalar)
  | comp (xs : List Scalar)
  deriving DecidableEq, Repr, Inhabited

instance : Coe Scalar Value := ⟨.scalar⟩

namespace Scalar

/-- Reading a Boolean consumes it. -/
def asBool : Scalar → Res Bool
  | .bool b => .ok b
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

def asU32 : Scalar → Res (BitVec 32)
  | .u32 v => .ok v
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

def asPtr : Scalar → Res Ptr
  | .ptr p => .ok p
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- Memory representation of a stored integer. -/
def toCell (ty : ElemTy) : Scalar → Res (BitVec 64)
  | .u32 v => if ty = .u32 then .ok (v.setWidth 64) else .ub .illTyped
  | .u64 v => if ty = .u64 then .ok v else .ub .illTyped
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

def ofCell (ty : ElemTy) (v : BitVec 64) : Scalar := match ty with
  | .u32 => .u32 (v.setWidth 32)
  | .u64 => .u64 v

end Scalar

def Value.asScalar : Value → Res Scalar
  | .scalar s => .ok s
  | .comp _ => .ub .illTyped

/-! ## Memory -/

/-- One variable or descriptor binding: a runtime array. `none` cells are uninitialized. -/
structure Buffer where
  sc      : StorageClass
  binding : Nat
  ty      : ElemTy
  cells   : List (Option (BitVec 64))
  deriving DecidableEq, Repr, Inhabited

abbrev Mem := List Buffer

namespace Mem

def isAt (p : Ptr) (b : Buffer) : Bool := b.sc == p.sc && b.binding == p.binding

/-- The buffer behind `p` and the element index, or the reason `p` may not be dereferenced. -/
def resolve (m : Mem) (p : Ptr) : Res (Buffer × Nat) :=
  match m.find? (isAt p) with
  | none => .ub .outOfBoundsAccess
  | some b =>
    if b.ty ≠ p.ty then .ub .illTyped
    else if p.offset % p.ty.bytes ≠ 0 then .ub .misalignedAccess
    else if p.offset / p.ty.bytes < b.cells.length then .ok (b, p.offset / p.ty.bytes)
    else .ub .outOfBoundsAccess

def read (m : Mem) (p : Ptr) : Res (BitVec 64) := do
  let (b, i) ← m.resolve p
  match b.cells[i]? with
  | some (some v) => .ok v
  | _ => .ub .uninitializedRead

/-- Replace element `i` of the buffer behind `p`. -/
def set (m : Mem) (p : Ptr) (i : Nat) (v : BitVec 64) : Mem :=
  m.map fun b => if isAt p b then { b with cells := b.cells.set i (some v) } else b

def write (m : Mem) (p : Ptr) (v : BitVec 64) : Res Mem := do
  let (_, i) ← m.resolve p
  .ok (m.set p i v)

end Mem

/-- The memory location named in events. -/
def Ptr.loc (p : Ptr) : MemLoc := ⟨p.sc, p.binding, p.offset⟩

/-- Pointers to `Function` and `Private` variables address the invocation's own memory. -/
def Ptr.isPrivate (p : Ptr) : Bool := p.sc == .function || p.sc == .private_

end LeanSpv.Simt
