import LeanSpv.Lift.SsaValidate

/-!
# Type rules (`LeanSpv.Lift.TypeCheck`)

One rule per instruction of the integer compute subset. Instructions without a rule are accepted here
and refused by the lifter if it has no meaning for them.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Simt

structure TypeError where
  function : Id
  op       : Opcode
  result   : Id
  what     : String
  deriving Repr, Inhabited

instance : ToString TypeError where
  toString e := s!"function {e.function}: {e.op}{if e.result = 0 then "" else s!" (id {e.result})"}: {e.what}"

/-- Types of the ids in scope of a function. -/
abbrev TypeEnv := IdMap Ty

/-- Component count of a scalar or vector, and what a component is. -/
def Ty.vecOf? : Ty → Option (Nat × Leaf)
  | .vec n e => (e.scalar?).map (n, ·)
  | t => (t.scalar?).map (1, ·)

def Ty.isVec : Ty → Bool
  | .vec .. => true
  | _ => false

/-- Integer scalar or vector. -/
def Ty.isInt (t : Ty) : Bool := match t.component with | .int .. => true | _ => false
def Ty.isBool (t : Ty) : Bool := t.component = .bool

/-- Same component count, and same components if `leaf`. -/
def sameVec (leaf : Bool) (a b : Ty) : Bool := a.isVec == b.isVec && match a.vecOf?, b.vecOf? with
  | some (n, x), some (m, y) => n == m && (!leaf || x == y)
  | _, _ => false

/-- What is wrong with the instruction, if anything. `ret` is the return type of the function. -/
def typeRule (t : ModuleTable) (env : TypeEnv) (ret : Ty) (i : Inst) : Option String :=
  let ty? (x : Id) : Option Ty := env[x]?
  let known (x : Id) (k : Ty → Option String) : Option String := match ty? x with
    | some a => k a
    | none => some s!"operand {x} has no type"
  let test (b : Bool) (m : String) : Option String := if b then none else some m
  let ws := i.raw.operands.toList
  let res : Ty := (i.resultType?.bind (t.types[·]?)).getD .void
  -- scopes and memory semantics
  let constants (xs : List Id) := (xs.find? fun x => (t.constNat? x).isNone).map fun x =>
    s!"operand {x} is not an integer constant"
  let operand (x : Id) := known x fun a => test (a = res) s!"operand of type {a}, but the result is {res}"
  let atomic (p : Id) (xs : List Id) := (known p (fun
    | .ptr _ q => test (q = res && q.isInt && !q.isVec) s!"atomic access to {q} giving {res}"
    | p => some s!"atomic access through {p}")).or (constants xs)
  let noType := i.resultType?.any fun x => (t.types[x]?).isNone
  if noType then some "the result type is not a type" else
  match i.op, ws with
  | .OpIAdd, [_, _, a, b] | .OpISub, [_, _, a, b] | .OpIMul, [_, _, a, b] | .OpUDiv, [_, _, a, b]
  | .OpUMod, [_, _, a, b] | .OpSDiv, [_, _, a, b] | .OpSRem, [_, _, a, b] | .OpSMod, [_, _, a, b]
  | .OpBitwiseAnd, [_, _, a, b] | .OpBitwiseOr, [_, _, a, b] | .OpBitwiseXor, [_, _, a, b] =>
    known a fun a => known b fun b =>
      test (res.isInt && a.isInt && b.isInt && sameVec true res a && sameVec true res b)
        s!"integer operation on {a} and {b} giving {res}"
  | .OpShiftLeftLogical, [_, _, a, b] | .OpShiftRightLogical, [_, _, a, b]
  | .OpShiftRightArithmetic, [_, _, a, b] =>
    known a fun a => known b fun b =>
      test (res.isInt && a.isInt && b.isInt && sameVec true res a && sameVec false res b)
        s!"shift of {a} by {b} giving {res}"
  | .OpIEqual, [_, _, a, b] | .OpINotEqual, [_, _, a, b]
  | .OpULessThan, [_, _, a, b] | .OpULessThanEqual, [_, _, a, b]
  | .OpUGreaterThan, [_, _, a, b] | .OpUGreaterThanEqual, [_, _, a, b]
  | .OpSLessThan, [_, _, a, b] | .OpSLessThanEqual, [_, _, a, b]
  | .OpSGreaterThan, [_, _, a, b] | .OpSGreaterThanEqual, [_, _, a, b] =>
    known a fun a => known b fun b =>
      test (res.isBool && a.isInt && b.isInt && sameVec true a b && sameVec false res a)
        s!"comparison of {a} and {b} giving {res}"
  | .OpLogicalAnd, [_, _, a, b] | .OpLogicalOr, [_, _, a, b] | .OpLogicalEqual, [_, _, a, b]
  | .OpLogicalNotEqual, [_, _, a, b] =>
    known a fun a => known b fun b => test (res.isBool && a = res && b = res)
      s!"logical operation on {a} and {b} giving {res}"
  | .OpLogicalNot, [_, _, a] => known a fun a => test (res.isBool && a = res) s!"negation of {a} giving {res}"
  | .OpNot, [_, _, a] | .OpSNegate, [_, _, a] | .OpBitReverse, [_, _, a] =>
    known a fun a => test (res.isInt && sameVec true a res) s!"integer operation on {a} giving {res}"
  | .OpUConvert, [_, _, a] | .OpSConvert, [_, _, a] =>
    known a fun a => test (res.isInt && a.isInt && sameVec false a res && !sameVec true a res)
      s!"conversion of {a} to {res}"
  | .OpSelect, [_, _, c, a, b] =>
    known c fun c => known a fun a => known b fun b =>
      test (c.isBool && a = res && b = res && (c = .bool || sameVec false c res))
        s!"selection by {c} between {a} and {b} giving {res}"
  | .OpLoad, _ :: _ :: p :: _ => known p (fun
    | .ptr _ q => test (q = res) s!"load of {q} as {res}"
    | p => some s!"load through {p}")
  | .OpStore, p :: x :: _ => known p (fun
    | .ptr _ q => known x fun x => test (q = x) s!"store of {x} to {q}"
    | p => some s!"store through {p}")
  | .OpAccessChain, _ :: _ :: p :: is | .OpInBoundsAccessChain, _ :: _ :: p :: is => known p (fun
    | .ptr sc q => match walk q is with
      | some r => test (res = .ptr sc r) s!"access chain to {r} in {repr sc} giving {res}"
      | none => some s!"access chain leaves {q}"
    | p => some s!"access chain through {p}")
  | .OpPhi, _ :: _ :: ps => (Cfg.pairUp ps).findSome? fun (x, b) =>
      known x fun x => test (x = res) s!"{x} from block {b}, but the result is {res}"
  | .OpBranchConditional, c :: _ => known c fun c => test (c = .bool) s!"condition of type {c}"
  | .OpSwitch, s :: _ => known s fun s => test (s.isInt && !s.isVec) s!"selector of type {s}"
  | .OpReturn, _ => test (ret = .void) s!"return without the {ret} value"
  | .OpReturnValue, [x] => known x fun x => test (x = ret) s!"returns {x}, not {ret}"
  | .OpFunctionCall, _ :: _ :: f :: as => known f (fun
    | .func r ps =>
      let want := ps.toList.map (·.2)
      match as.mapM ty? with
      | some got => test (r = res && got = want) s!"call of {(Ty.func r ps)} with {got.map toString}"
      | none => some "an argument has no type"
    | f => some s!"call of {f}")
  | .OpCompositeExtract, _ :: _ :: a :: is => known a fun a =>
      match a.walk (is.map (·.toNat)) with
      | some (r, _, _) => test (r = res) s!"component of type {r} as {res}"
      | none => some s!"component outside {a}"
  | .OpCompositeConstruct, _ :: _ :: xs => match xs.mapM ty? with
      | some got => test ((got.mapM Ty.shape).map (·.flatten) == res.shape && res.shape.isSome)
          s!"{got.map toString} do not make up {res}"
      | none => some "a constituent has no type"
  | .OpAtomicIAdd, [_, _, p, s, m, x] | .OpAtomicISub, [_, _, p, s, m, x]
  | .OpAtomicOr, [_, _, p, s, m, x] | .OpAtomicAnd, [_, _, p, s, m, x]
  | .OpAtomicXor, [_, _, p, s, m, x] | .OpAtomicUMin, [_, _, p, s, m, x]
  | .OpAtomicUMax, [_, _, p, s, m, x] | .OpAtomicExchange, [_, _, p, s, m, x] =>
    (atomic p [s, m]).or (operand x)
  | .OpAtomicCompareExchange, [_, _, p, s, m, m', x, y] =>
    ((atomic p [s, m, m']).or (operand x)).or (operand y)
  | .OpAtomicLoad, [_, _, p, s, m] | .OpAtomicIIncrement, [_, _, p, s, m]
  | .OpAtomicIDecrement, [_, _, p, s, m] => atomic p [s, m]
  | .OpControlBarrier, xs | .OpMemoryBarrier, xs => constants xs
  -- the integer instructions of GLSL.std.450 work componentwise at one width
  | .OpExtInst, _ :: _ :: set :: _ :: args =>
    if res.isInt && t.extSets[set]? = some "GLSL.std.450" then
      args.findSome? fun x => known x fun a => test (a.isInt && sameVec true a res) s!"operand of type {a} for {res}"
    else none
  | _, _ => none
where
  walk : Ty → List Id → Option Ty
    | q, [] => some q
    | .struct fs, i :: is => do walk (← (Ty.struct fs).member? (← t.constNat? i)).1 is
    | q, i :: is => do
      if !(← env[i]?).isInt then failure
      walk (← q.element?).1 is

/-- Types of all ids in scope of `f`; result types must be declared types. -/
def typeEnv (t : ModuleTable) (v : ModuleView) (f : Function) : TypeEnv :=
  let add (m : TypeEnv) (i : Inst) : TypeEnv :=
    match i.resultType?.bind (t.types[·]?), i.resultId? with
    | some ty, some x => m.insert x ty
    | _, _ => m
  let env := v.functions.foldl (fun m g => match g.header.raw.operands[3]?.bind (t.types[·]?) with
    | some ty => m.insert g.id ty
    | none => m) t.typeOf
  f.blocks.foldl (fun m b => b.body.foldl add m) (f.params.foldl add env)

def checkFnTypes (t : ModuleTable) (v : ModuleView) (f : Function) : Except TypeError Unit :=
  let env := typeEnv t v f
  let ret := (f.header.resultType?.bind (t.types[·]?)).getD .void
  checkAll (fun b => checkAll (fun i => match typeRule t env ret i with
    | none => .ok ()
    | some e => .error ⟨f.id, i.op, i.resultId?.getD 0, e⟩) (b.body ++ [b.terminator])) f.blocks

def checkTypes (t : ModuleTable) (v : ModuleView) : Except TypeError Unit :=
  checkAll (checkFnTypes t v) v.functions

/-- Every instruction of every function satisfies its type rule. -/
def WellTyped (t : ModuleTable) (v : ModuleView) : Prop :=
  ∀ f ∈ v.functions, ∀ b ∈ f.blocks, ∀ i ∈ b.body ++ [b.terminator],
    typeRule t (typeEnv t v f) ((f.header.resultType?.bind (t.types[·]?)).getD .void) i = none

theorem checkTypes_sound {t : ModuleTable} {v : ModuleView} (h : checkTypes t v = .ok ()) :
    WellTyped t v := by
  intro f hf b hb i hi
  have := checkAll_ok (checkAll_ok (checkAll_ok h f hf) b hb) i hi
  split at this
  · assumption
  · cases this

#leanspv_verify_axioms checkTypes_sound

end LeanSpv.Lift
