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
  /-- A control barrier was not executed by every invocation it synchronizes. -/
  | divergentBarrier
  /-- An operand that must be dynamically uniform differs between the lanes of a group. -/
  | nonUniformOperand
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

/-- Integer types a pointer can point to. -/
inductive ElemTy where
  | u8
  | u16
  | u32
  | u64
  deriving DecidableEq, Repr, Inhabited

/-- Size (and array stride) in bytes. -/
def ElemTy.bytes : ElemTy → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- Width in bits. -/
def ElemTy.bits : ElemTy → Nat
  | .u8 => 8
  | .u16 => 16
  | .u32 => 32
  | .u64 => 64

/-- The low `ty.bits` bits of `v`. -/
def ElemTy.trunc (ty : ElemTy) (v : BitVec 64) : BitVec 64 := (v.setWidth ty.bits).setWidth 64

/-- The scalars of a composite in memory with their byte offsets: a vector, or a structure or array
with any `Offset`s and `ArrayStride`s. -/
abbrev MemLayout := List (Nat × ElemTy)

/-- `n` consecutive scalars, such as a `uvec4`. -/
def ElemTy.vec (ty : ElemTy) (n : Nat) : MemLayout := (List.range n).map fun i => (ty.bytes * i, ty)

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
  | u8 (v : BitVec 8)
  | u16 (v : BitVec 16)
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

/-- An unsigned index, count or selector as a number. -/
def asIndex : Scalar → Res Nat
  | .u8 v => .ok v.toNat
  | .u16 v => .ok v.toNat
  | .u32 v => .ok v.toNat
  | .u64 v => .ok v.toNat
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- The sign bit of an integer. -/
def msb : Scalar → Bool
  | .u8 v => v.msb
  | .u16 v => v.msb
  | .u32 v => v.msb
  | .u64 v => v.msb
  | _ => false

/-- An index into an array. "Each index in Indexes … is treated as signed" if its type is, and then a negative
one is out of bounds, however long the array is. -/
def asElement (signed : Bool) (s : Scalar) : Res Nat :=
  if signed && s.msb then .ub .outOfBoundsAccess else s.asIndex

@[simp] theorem asElement_unsigned (s : Scalar) : s.asElement false = s.asIndex := rfl

/-- A stored integer, zero-extended. -/
def toCell (ty : ElemTy) : Scalar → Res (BitVec 64)
  | .u8 v => if ty = .u8 then .ok (v.setWidth 64) else .ub .illTyped
  | .u16 v => if ty = .u16 then .ok (v.setWidth 64) else .ub .illTyped
  | .u32 v => if ty = .u32 then .ok (v.setWidth 64) else .ub .illTyped
  | .u64 v => if ty = .u64 then .ok v else .ub .illTyped
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

def ofCell (ty : ElemTy) (v : BitVec 64) : Scalar := match ty with
  | .u8 => .u8 (v.setWidth 8)
  | .u16 => .u16 (v.setWidth 16)
  | .u32 => .u32 (v.setWidth 32)
  | .u64 => .u64 v

end Scalar

/-- The components of a composite, or the scalar itself. -/
def Value.scalars : Value → List Scalar
  | .scalar s => [s]
  | .comp xs => xs

def Value.asScalar : Value → Res Scalar
  | .scalar s => .ok s
  | .comp _ => .ub .illTyped

/-! ## Memory

Memory is bytes. A variable or descriptor binding has no element type: the width of an access is that
of the pointer it goes through, so one storage buffer can hold a structure of 8-, 16-, 32- and 64-bit
members, and a value written at one width can be read back at another. Multi-byte integers are little
endian, as Vulkan requires. -/

/-- One variable or descriptor binding. `none` bytes are uninitialized. A buffer is read-only if no shader of the
dispatch can write it, like push constants. Its contents are fixed then, and every load returns them. -/
structure Buffer where
  sc       : StorageClass
  binding  : Nat
  bytes    : List (Option (BitVec 8))
  readOnly : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev Mem := List Buffer

/-- The `n` low bytes of `v`, least significant first. -/
def leBytes : Nat → BitVec 64 → List (BitVec 8)
  | 0, _ => []
  | n + 1, v => v.setWidth 8 :: leBytes n (v >>> 8)

/-- The number with the given bytes, least significant first. -/
def ofLeBytes : List (BitVec 8) → BitVec 64
  | [] => 0
  | b :: bs => b.setWidth 64 ||| (ofLeBytes bs <<< 8)

/-- The bytes, if all are initialized. -/
def initialized : List (Option (BitVec 8)) → Option (List (BitVec 8))
  | [] => some []
  | some b :: bs => (initialized bs).map (b :: ·)
  | none :: _ => none

/-- `bs` with `ws` in place of the bytes from `off` on, if there are that many. -/
def splice (bs : List (Option (BitVec 8))) (off : Nat) (ws : List (BitVec 8)) :
    List (Option (BitVec 8)) :=
  if off + ws.length ≤ bs.length then bs.take off ++ (ws.map some ++ bs.drop (off + ws.length)) else bs

/-- Bytes of an array element. -/
def elemBytes (ty : ElemTy) : Option (BitVec 64) → List (Option (BitVec 8))
  | none => List.replicate ty.bytes none
  | some v => (leBytes ty.bytes v).map some

/-- A buffer holding an array of `ty`. -/
def Buffer.ofWords (sc : StorageClass) (binding : Nat) (ty : ElemTy)
    (cells : List (Option (BitVec 64))) : Buffer := ⟨sc, binding, cells.flatMap (elemBytes ty), false⟩

/-- Store `v` as a `ty` at byte `off`; a read-only buffer stays as it is. -/
def Buffer.store (b : Buffer) (off : Nat) (ty : ElemTy) (v : BitVec 64) : Buffer :=
  { b with bytes := if b.readOnly then b.bytes else splice b.bytes off (leBytes ty.bytes v) }

/-! ### Device addresses

`PhysicalStorageBuffer64`: the buffer with binding `b > 0` occupies the 4 GiB from device address
`b * 2^32`. The first 4 GiB, and with them the null pointer, are never mapped. -/

/-- The device address of a pointer. -/
def Ptr.address (p : Ptr) : BitVec 64 := BitVec.ofNat 64 (p.binding * 2 ^ 32 + p.offset)

/-- The pointer with a given device address. Making one is always defined; accessing memory through an
address that is not in a buffer is not. -/
def Ptr.ofAddress (ty : ElemTy) (a : BitVec 64) : Ptr :=
  ⟨.physicalStorageBuffer, a.toNat / 2 ^ 32, a.toNat % 2 ^ 32, ty⟩

/-- Does the pointer point into the unmapped first 4 GiB? -/
def Ptr.isNull (p : Ptr) : Bool := p.sc == .physicalStorageBuffer && p.binding == 0

namespace Mem

def isAt (p : Ptr) (b : Buffer) : Bool := b.sc == p.sc && b.binding == p.binding

/-- The buffer `p` points into. -/
def at? (m : Mem) (p : Ptr) : Option Buffer := if p.isNull then none else m.find? (isAt p)

/-- The buffer behind `p`, or the reason `p` may not be dereferenced. Vulkan requires every scalar
access to be aligned to its size. -/
def resolve (m : Mem) (p : Ptr) : Res Buffer :=
  match m.at? p with
  | none => .ub .outOfBoundsAccess
  | some b =>
    if p.offset % p.ty.bytes ≠ 0 then .ub .misalignedAccess
    else if p.offset + p.ty.bytes ≤ b.bytes.length then .ok b
    else .ub .outOfBoundsAccess

def read (m : Mem) (p : Ptr) : Res (BitVec 64) := do
  let b ← m.resolve p
  match initialized ((b.bytes.drop p.offset).take p.ty.bytes) with
  | some bs => .ok (ofLeBytes bs)
  | none => .ub .uninitializedRead

/-- Store through `p` without checks. -/
def set (m : Mem) (p : Ptr) (v : BitVec 64) : Mem :=
  m.map fun b => if isAt p b then b.store p.offset p.ty v else b

def write (m : Mem) (p : Ptr) (v : BitVec 64) : Res Mem := do
  let b ← m.resolve p
  if b.readOnly then .ub .illTyped else .ok (m.set p v)

end Mem

/-- The memory location named in events. -/
def Ptr.loc (p : Ptr) : MemLoc := ⟨p.sc, p.binding, p.offset⟩

/-- Pointers to `Function` and `Private` variables address the invocation's own memory. -/
def Ptr.isPrivate (p : Ptr) : Bool := p.sc == .function || p.sc == .private_

/-! ## Laws of byte memory -/

theorem leBytes_length : ∀ (n : Nat) (v : BitVec 64), (leBytes n v).length = n
  | 0, _ => rfl
  | n + 1, v => by rw [leBytes, List.length_cons, leBytes_length n]

theorem getLsbD_ofLeBytes_leBytes : ∀ (n : Nat) (v : BitVec 64) (i : Nat),
    (ofLeBytes (leBytes n v)).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, v, i => by simp [leBytes, ofLeBytes]
  | n + 1, v, i => by
    simp only [leBytes, ofLeBytes, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, getLsbD_ofLeBytes_leBytes n, BitVec.getLsbD_ushiftRight]
    by_cases h64 : i < 64
    · by_cases h8 : i < 8
      · simp [h64, h8, show i < 8 * (n + 1) by omega]
      · have : 8 + (i - 8) = i := by omega
        simp [h64, h8, this, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
    · simp [h64, BitVec.getLsbD_of_ge v i (by omega)]

theorem ElemTy.bits_eq (ty : ElemTy) : ty.bits = 8 * ty.bytes := by cases ty <;> rfl

theorem ElemTy.bytes_pos (ty : ElemTy) : 0 < ty.bytes := by cases ty <;> decide

/-- Reading back the bytes of a stored integer. -/
theorem ofLeBytes_leBytes (ty : ElemTy) (v : BitVec 64) :
    ofLeBytes (leBytes ty.bytes v) = ty.trunc v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofLeBytes_leBytes, ElemTy.trunc, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    ElemTy.bits_eq]
  simp [hi]

@[simp] theorem ElemTy.trunc_u64 (v : BitVec 64) : ElemTy.u64.trunc v = v := by
  simp [ElemTy.trunc, ElemTy.bits]

/-- A zero-extended `u32` survives a 32-bit store. -/
@[simp] theorem ElemTy.trunc_u32 (v : BitVec 32) :
    ElemTy.u32.trunc (v.setWidth 64) = v.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [ElemTy.trunc, ElemTy.bits, BitVec.toNat_setWidth]; omega

theorem splice_length (bs : List (Option (BitVec 8))) (off : Nat) (ws : List (BitVec 8)) :
    (splice bs off ws).length = bs.length := by
  unfold splice
  split
  · simp only [List.length_append, List.length_take, List.length_map, List.length_drop]; omega
  · rfl

theorem initialized_map_some : ∀ bs : List (BitVec 8), initialized (bs.map some) = some bs
  | [] => rfl
  | b :: bs => by simp [initialized, initialized_map_some bs]

theorem elemBytes_length (ty : ElemTy) (c : Option (BitVec 64)) :
    (elemBytes ty c).length = ty.bytes := by
  cases c <;> simp [elemBytes, leBytes_length]

theorem flatMap_elemBytes_length (ty : ElemTy) : ∀ cells : List (Option (BitVec 64)),
    (cells.flatMap (elemBytes ty)).length = ty.bytes * cells.length
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, List.length_append, elemBytes_length, flatMap_elemBytes_length ty cs,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem Buffer.ofWords_length (sc : StorageClass) (bi : Nat) (ty : ElemTy)
    (cells : List (Option (BitVec 64))) :
    (Buffer.ofWords sc bi ty cells).bytes.length = ty.bytes * cells.length :=
  flatMap_elemBytes_length ty cells

/-- Element `i` of an array is the bytes from `ty.bytes * i` on. -/
theorem flatMap_elemBytes_split {ty : ElemTy} : ∀ {cells : List (Option (BitVec 64))} {i : Nat}
    {c : Option (BitVec 64)}, cells[i]? = some c → ∃ as bs, as.length = ty.bytes * i ∧
      cells.flatMap (elemBytes ty) = as ++ (elemBytes ty c ++ bs) ∧
      ∀ c', (cells.set i c').flatMap (elemBytes ty) = as ++ (elemBytes ty c' ++ bs)
  | [], i, c, h => by simp at h
  | d :: cells, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], cells.flatMap (elemBytes ty), rfl, by simp, fun c' => by simp⟩
  | d :: cells, i + 1, c, h => by
    obtain ⟨as, bs, h1, h2, h3⟩ := flatMap_elemBytes_split (ty := ty) (cells := cells) (i := i) (c := c)
      (by simpa using h)
    refine ⟨elemBytes ty d ++ as, bs, ?_, ?_, fun c' => ?_⟩
    · rw [List.length_append, elemBytes_length, h1, Nat.mul_succ, Nat.add_comm]
    · rw [List.flatMap_cons, h2, List.append_assoc]
    · rw [List.set_cons_succ, List.flatMap_cons, h3, List.append_assoc]

/-- Storing an element replaces it and nothing else. -/
theorem Buffer.store_ofWords {sc : StorageClass} {bi : Nat} {ty : ElemTy}
    {cells : List (Option (BitVec 64))} {i : Nat} (hi : i < cells.length) (v : BitVec 64) :
    (Buffer.ofWords sc bi ty cells).store (ty.bytes * i) ty v =
      Buffer.ofWords sc bi ty (cells.set i (some v)) := by
  obtain ⟨as, bs, h1, h2, h3⟩ := flatMap_elemBytes_split (ty := ty)
    (List.getElem?_eq_getElem hi)
  have hl := elemBytes_length ty cells[i]
  have hb : ty.bytes * i + ty.bytes ≤ (as ++ (elemBytes ty cells[i] ++ bs)).length := by
    simp only [List.length_append, hl, h1]; omega
  simp only [Buffer.store, Buffer.ofWords, h2, h3, splice, leBytes_length, hb, ite_true]
  congr 1
  have hd : (elemBytes ty cells[i] ++ bs).drop ty.bytes = bs := by rw [← hl, List.drop_left]
  rw [← h1, List.take_left, ← List.drop_drop, List.drop_left, hd]
  rfl

namespace Mem

theorem resolve_ofWords {m : Mem} {p : Ptr} {sc : StorageClass} {bi i : Nat}
    {cells : List (Option (BitVec 64))} (hf : m.at? p = some (.ofWords sc bi p.ty cells))
    (ho : p.offset = p.ty.bytes * i) (hi : i < cells.length) :
    m.resolve p = .ok (.ofWords sc bi p.ty cells) := by
  have : p.offset + p.ty.bytes ≤ (Buffer.ofWords sc bi p.ty cells).bytes.length := by
    rw [Buffer.ofWords_length, ho, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  unfold resolve
  rw [hf]
  simp only [this, ite_true]
  rw [ho, Nat.mul_mod_right]; rfl

/-- Reading element `i` of an array through a pointer of its element type. -/
theorem read_ofWords {m : Mem} {p : Ptr} {sc : StorageClass} {bi i : Nat}
    {cells : List (Option (BitVec 64))} {v : BitVec 64}
    (hf : m.at? p = some (.ofWords sc bi p.ty cells)) (ho : p.offset = p.ty.bytes * i)
    (hv : cells[i]? = some (some v)) : m.read p = .ok (p.ty.trunc v) := by
  obtain ⟨as, bs, h1, h2, -⟩ := flatMap_elemBytes_split (ty := p.ty) hv
  have hl := elemBytes_length p.ty (some v)
  rw [read, resolve_ofWords hf ho (List.getElem?_eq_some_iff.mp hv).1]
  simp only [Res.ok_bind, Buffer.ofWords, h2]
  rw [ho, ← h1, List.drop_left, ← hl, List.take_left, elemBytes, initialized_map_some,
    ← ofLeBytes_leBytes]

theorem write_ofWords {m : Mem} {p : Ptr} {sc : StorageClass} {bi i : Nat}
    {cells : List (Option (BitVec 64))} (v : BitVec 64)
    (hf : m.at? p = some (.ofWords sc bi p.ty cells)) (ho : p.offset = p.ty.bytes * i)
    (hi : i < cells.length) : m.write p v = .ok (m.set p v) := by
  rw [write, resolve_ofWords hf ho hi]; rfl

/-- No access through a null pointer is defined. -/
theorem null_unmapped (m : Mem) {p : Ptr} (h : p.isNull = true) (v : BitVec 64) :
    m.read p = .ub .outOfBoundsAccess ∧ m.write p v = .ub .outOfBoundsAccess := by
  simp [read, write, resolve, at?, h]

end Mem

/-- Converting a pointer to its device address and back gives the same pointer. -/
theorem Ptr.ofAddress_address {p : Ptr} (hs : p.sc = .physicalStorageBuffer)
    (hb : p.binding < 2 ^ 32) (ho : p.offset < 2 ^ 32) : Ptr.ofAddress p.ty p.address = p := by
  obtain ⟨sc, b, o, ty⟩ := p
  simp only at hs hb ho
  subst hs
  simp only [Ptr.ofAddress, Ptr.address, BitVec.toNat_ofNat, Ptr.mk.injEq, true_and, and_true]
  omega

theorem Ptr.address_ofAddress (ty : ElemTy) (a : BitVec 64) : (Ptr.ofAddress ty a).address = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [Ptr.ofAddress, Ptr.address, BitVec.toNat_ofNat]
  omega

#leanspv_verify_axioms ofLeBytes_leBytes
#leanspv_verify_axioms Buffer.store_ofWords
#leanspv_verify_axioms Mem.read_ofWords
#leanspv_verify_axioms Mem.write_ofWords
#leanspv_verify_axioms Mem.null_unmapped
#leanspv_verify_axioms Ptr.ofAddress_address
#leanspv_verify_axioms Ptr.address_ofAddress


end LeanSpv.Simt
