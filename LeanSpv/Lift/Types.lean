import LeanSpv.Binary.Validate
import LeanSpv.Simt.Value

/-!
# Types of compute modules (`LeanSpv.Lift.Types`)

`Ty` is the type system of SPIR-V compute shaders; `TypeTable.build` reads it off the global section.
A value of any type is a flat list of *leaves* (Booleans and integers), which is how registers hold
composites; `leafOffsets` gives the byte position of each leaf in memory, from the member `Offset`s and
the `ArrayStride`s of the module.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Simt

mutual
/-- Types. Strides and offsets are in bytes; types without an explicit layout (`Function`, `Private` and
`Workgroup` variables) get a packed one. -/
inductive Ty where
  | void
  | bool
  | int (width : Nat) (signed : Bool)
  | vec (n : Nat) (elem : Ty)
  | array (elem : Ty) (count stride : Nat)
  | runtimeArray (elem : Ty) (stride : Nat)
  | struct (fields : Fields)
  | ptr (sc : StorageClass) (pointee : Ty)
  | func (ret : Ty) (params : Fields)
  /-- A type no compute kernel of integers needs: floats, images, samplers. -/
  | other (op : String)
/-- Struct members with their offsets; function parameters, with offset 0. -/
inductive Fields where
  | nil
  | cons (offset : Nat) (ty : Ty) (rest : Fields)
end

deriving instance DecidableEq for Ty, Fields
deriving instance Repr for Ty, Fields

instance : Inhabited Ty := ⟨.void⟩
instance : Inhabited Fields := ⟨.nil⟩

namespace Fields

def toList : Fields → List (Nat × Ty)
  | .nil => []
  | .cons o t r => (o, t) :: r.toList

def ofList : List (Nat × Ty) → Fields
  | [] => .nil
  | (o, t) :: r => .cons o t (ofList r)

theorem toList_ofList : ∀ l, (ofList l).toList = l
  | [] => rfl
  | (_, _) :: r => by simp [ofList, toList, toList_ofList r]

end Fields

mutual
def Ty.toStr : Ty → String
  | .void => "void"
  | .bool => "bool"
  | .int w s => s!"{if s then "i" else "u"}{w}"
  | .vec n e => s!"vec{n}<{e.toStr}>"
  | .array e n s => s!"array<{e.toStr}, {n}, stride {s}>"
  | .runtimeArray e s => s!"array<{e.toStr}, stride {s}>"
  | .struct fs => "struct{" ++ fs.toStr ++ "}"
  | .ptr sc t => s!"ptr<{(repr sc).pretty.splitOn "." |>.getLast!}, {t.toStr}>"
  | .func r ps => s!"fn({ps.toStr}) -> {r.toStr}"
  | .other op => op
def Fields.toStr : Fields → String
  | .nil => ""
  | .cons o t .nil => s!"{t.toStr} @{o}"
  | .cons o t r => s!"{t.toStr} @{o}, {r.toStr}"
end

instance : ToString Ty := ⟨Ty.toStr⟩

/-! ## Leaves and layout -/

/-- A scalar component of a value. -/
inductive Leaf where
  | bool
  | i32
  | i64
  deriving DecidableEq, Repr, Inhabited

def Leaf.bytes : Leaf → Nat
  | .bool | .i32 => 4
  | .i64 => 8

mutual
/-- Size in bytes: the end of the last leaf. For a runtime array, of an empty one. -/
def Ty.size : Ty → Nat
  | .bool => 4
  | .int w _ => w / 8
  | .vec n e => n * e.size
  | .array _ n s => n * s
  | .struct fs => fs.size
  | _ => 0
def Fields.size : Fields → Nat
  | .nil => 0
  | .cons o t r => max (o + t.size) r.size
end

mutual
/-- The leaves of a value with the byte offset of each from `base`, in component order. `none` if the
type has no register representation. -/
def Ty.leafOffsets (base : Nat) : Ty → Option (List (Nat × Leaf))
  | .bool => some [(base, .bool)]
  | .int 32 _ => some [(base, .i32)]
  | .int 64 _ => some [(base, .i64)]
  | .vec n e => (List.range n).foldr (fun i acc => do
      return (← e.leafOffsets (base + i * e.size)) ++ (← acc)) (some [])
  | .array e n s => (List.range n).foldr (fun i acc => do
      return (← e.leafOffsets (base + i * s)) ++ (← acc)) (some [])
  | .struct fs => fs.leafOffsets base
  | _ => none
def Fields.leafOffsets (base : Nat) : Fields → Option (List (Nat × Leaf))
  | .nil => some []
  | .cons o t r => do return (← t.leafOffsets (base + o)) ++ (← r.leafOffsets base)
end

mutual
/-- Number of leaves. -/
def Ty.arity : Ty → Nat
  | .bool | .int .. | .ptr .. => 1
  | .vec n e | .array e n _ => n * e.arity
  | .struct fs => fs.arity
  | _ => 0
def Fields.arity : Fields → Nat
  | .nil => 0
  | .cons _ t r => t.arity + r.arity
end

mutual
/-- Do all leaves, including those of a runtime array, satisfy `p`? -/
def Ty.allLeaves (p : Leaf → Bool) : Ty → Bool
  | .bool => p .bool
  | .int 32 _ => p .i32
  | .int 64 _ => p .i64
  | .vec _ e | .array e _ _ | .runtimeArray e _ => e.allLeaves p
  | .struct fs => fs.allLeaves p
  | _ => false
def Fields.allLeaves (p : Leaf → Bool) : Fields → Bool
  | .nil => true
  | .cons _ t r => t.allLeaves p && r.allLeaves p
end

/-- Is the type a scalar? -/
def Ty.scalar? : Ty → Option Leaf
  | .bool => some .bool
  | .int 32 _ => some .i32
  | .int 64 _ => some .i64
  | _ => none

/-- Component type of a scalar or vector. -/
def Ty.component : Ty → Ty
  | .vec _ e => e
  | t => t

/-- Same type up to signedness and layout, which registers do not record. -/
def Ty.shape (t : Ty) : Option (List Leaf) := (t.leafOffsets 0).map (·.map (·.2))

/-- One step of an access chain or composite index with a constant index: the member type, its byte
offset, and the number of leaves before it. -/
def Ty.member? (t : Ty) (i : Nat) : Option (Ty × Nat × Nat) := match t with
  | .vec n e => if i < n then some (e, i * e.size, i * e.arity) else none
  | .array e n s => if i < n then some (e, i * s, i * e.arity) else none
  | .runtimeArray e s => some (e, i * s, 0)
  | .struct fs => go i fs 0
  | _ => none
where
  go : Nat → Fields → Nat → Option (Ty × Nat × Nat)
    | _, .nil, _ => none
    | 0, .cons o t _, k => some (t, o, k)
    | i + 1, .cons _ t r, k => go i r (k + t.arity)

/-- Element type, stride and bound for an index that is not a constant. -/
def Ty.element? : Ty → Option (Ty × Nat × Option Nat)
  | .vec n e => some (e, e.size, some n)
  | .array e n s => some (e, s, some n)
  | .runtimeArray e s => some (e, s, none)
  | _ => none

/-- Walk constant indices: the type reached, its byte offset and its first leaf. -/
def Ty.walk : Ty → List Nat → Option (Ty × Nat × Nat)
  | t, [] => some (t, 0, 0)
  | t, i :: is => do
    let (e, o, k) ← t.member? i
    let (r, o', k') ← e.walk is
    return (r, o + o', k + k')

/-- The Vulkan std430 example of the specification: a `uint`, then a 16-byte aligned `uvec4`, then an
array of `uvec2` with stride 8. -/
def exampleTy : Ty := .struct (.cons 0 (.int 32 false) (.cons 16 (.vec 4 (.int 32 false))
  (.cons 32 (.array (.vec 2 (.int 32 false)) 3 8) .nil)))

theorem example_walk : exampleTy.size = 56 ∧ exampleTy.arity = 11 ∧
    exampleTy.walk [1, 2] = some (.int 32 false, 24, 3) ∧
    exampleTy.walk [2, 1, 1] = some (.int 32 false, 44, 8) ∧ exampleTy.walk [2, 3] = none ∧
    (exampleTy.leafOffsets 0).map (·.map (·.1)) =
      some [0, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52] := by decide +kernel

#leanspv_verify_axioms example_walk

end LeanSpv.Lift
