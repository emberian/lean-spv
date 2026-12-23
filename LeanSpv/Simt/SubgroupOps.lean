import LeanSpv.Simt.AluUb

/-!
# Non-uniform subgroup collectives (`LeanSpv.Simt.SubgroupOps`)

`OpGroupNonUniform*` over an arbitrary set of active lanes `active : Fin n → Bool`. Wave32 is
`n = 32`, where `maskActive` reads the set off a `BitVec 32`; subgroups of up to 128 lanes are
covered because ballots are the `uvec4` SPIR-V specifies.

`groupEval op active args i` is the value lane `i` receives when the lanes in `active` execute `op`
with operands `args` as one group step.
-/

namespace LeanSpv.Simt

open LeanSpv.Core

/-- Reduction operators of `OpGroupNonUniform{IAdd,IMul,UMin,UMax,BitwiseAnd,BitwiseOr,BitwiseXor}`. -/
inductive ReduceOp where
  | iAdd | iMul | uMin | uMax | bitwiseAnd | bitwiseOr | bitwiseXor
  deriving DecidableEq, Repr, Inhabited

/-- Subgroup instructions; operands are supplied separately. `cluster` is only read by
`clusteredReduce`. -/
inductive GroupInstr where
  | elect
  | all
  | any
  | allEqual
  | ballot
  | ballotBitCount (g : GroupOp)
  | ballotFindLSB
  | ballotFindMSB
  | broadcastFirst
  /-- `OpGroupNonUniformBroadcast`; operands: value, invocation id. -/
  | broadcast
  /-- `OpGroupNonUniformQuadBroadcast`; operands: value, quad index. -/
  | quadBroadcast
  /-- `OpGroupNonUniformQuadSwap` in direction 0 (horizontal), 1 (vertical) or 2 (diagonal). -/
  | quadSwap (direction : Nat)
  | shuffle
  | shuffleXor
  | shuffleUp
  | shuffleDown
  | arith (op : ReduceOp) (g : GroupOp) (cluster : Nat := 0)
  deriving DecidableEq, Repr, Inhabited

/-- Active lanes of a Wave32 mask. -/
def maskActive (m : BitVec 32) (i : Fin 32) : Bool := m.getLsbD i

/-- The active lanes in ascending order. -/
def lanes {n : Nat} (active : Fin n → Bool) : List (Fin n) := (List.finRange n).filter active

theorem mem_lanes {n : Nat} {active : Fin n → Bool} {i : Fin n} :
    i ∈ lanes active ↔ active i = true := by
  simp [lanes, List.mem_finRange]

theorem lanes_nodup {n : Nat} (active : Fin n → Bool) : (lanes active).Nodup :=
  (List.nodup_finRange n).filter _

/-- Does lane `j` contribute to the result of lane `i`? -/
def participates (g : GroupOp) (cluster : Nat) (i j : Nat) : Bool := match g with
  | .reduce => true
  | .inclusiveScan => decide (j ≤ i)
  | .exclusiveScan => decide (j < i)
  | .clusteredReduce => decide (cluster ≠ 0 ∧ j / cluster = i / cluster)

/-! ## Ballots -/

/-- The 32-bit word whose bit `b` is `p b`. -/
def packBits (p : Nat → Bool) : BitVec 32 :=
  (BitVec.ofBoolListLE ((List.range 32).map p)).setWidth 32

theorem getLsbD_packBits (p : Nat → Bool) (b : Nat) :
    (packBits p).getLsbD b = (decide (b < 32) && p b) := by
  simp only [packBits, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  by_cases h : b < 32
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h]

/-- The four words of the ballot of the lanes satisfying `p`. -/
def ballotWords (p : Nat → Bool) : List Scalar :=
  (List.range 4).map fun w => .u32 (packBits fun b => p (32 * w + b))

/-- The `uvec4` ballot of the lanes satisfying `p`. -/
def packBallot (p : Nat → Bool) : Value := .comp (ballotWords p)

/-- Bit `i` of a ballot. -/
def ballotBit (ws : List Scalar) (i : Nat) : Res Bool := match ws[i / 32]? with
  | some (.u32 w) => .ok (w.getLsbD (i % 32))
  | some .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- The lanes below `n` whose ballot bit is set. -/
def ballotLanes (ws : List Scalar) : Nat → Res (List Nat)
  | 0 => .ok []
  | n + 1 => do
    let l ← ballotLanes ws n
    let b ← ballotBit ws n
    .ok (if b then l ++ [n] else l)

theorem ballotBit_words (p : Nat → Bool) {k : Nat} (h : k < 128) :
    ballotBit (ballotWords p) k = .ok (p k) := by
  have hw : k / 32 < 4 := by omega
  have : 32 * (k / 32) + k % 32 = k := Nat.div_add_mod k 32
  rw [ballotBit, ballotWords, List.getElem?_map, List.getElem?_range hw]
  simp only [Option.map_some, getLsbD_packBits, this, Nat.mod_lt k (by decide : 32 > 0),
    decide_true, Bool.true_and]

/-- Reading a packed ballot back gives exactly the lanes that were packed. -/
theorem ballotLanes_words (p : Nat → Bool) : ∀ n ≤ 128,
    ballotLanes (ballotWords p) n = .ok ((List.range n).filter p)
  | 0, _ => rfl
  | n + 1, h => by
    rw [ballotLanes, ballotLanes_words p n (by omega), ballotBit_words p (by omega)]
    simp only [Res.ok_bind, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases p n <;> simp

/-! ## Reductions -/

def ReduceOp.toBin : ReduceOp → Option BinOp
  | .iAdd => some .iAdd
  | .iMul => some .iMul
  | .bitwiseAnd => some .bitwiseAnd
  | .bitwiseOr => some .bitwiseOr
  | .bitwiseXor => some .bitwiseXor
  | .uMin | .uMax => none

def ReduceOp.eval (op : ReduceOp) (a b : Scalar) : Res Scalar := match op with
  | .uMin => match a, b with
    | .u8 a, .u8 b => .ok (.u8 (if a ≤ b then a else b))
    | .u16 a, .u16 b => .ok (.u16 (if a ≤ b then a else b))
    | .u32 a, .u32 b => .ok (.u32 (if a ≤ b then a else b))
    | .u64 a, .u64 b => .ok (.u64 (if a ≤ b then a else b))
    | .poison, _ | _, .poison => .ub .taintedPoison
    | _, _ => .ub .illTyped
  | .uMax => match a, b with
    | .u8 a, .u8 b => .ok (.u8 (if a ≤ b then b else a))
    | .u16 a, .u16 b => .ok (.u16 (if a ≤ b then b else a))
    | .u32 a, .u32 b => .ok (.u32 (if a ≤ b then b else a))
    | .u64 a, .u64 b => .ok (.u64 (if a ≤ b then b else a))
    | .poison, _ | _, .poison => .ub .taintedPoison
    | _, _ => .ub .illTyped
  | .iAdd => evalBin .iAdd a b
  | .iMul => evalBin .iMul a b
  | .bitwiseAnd => evalBin .bitwiseAnd a b
  | .bitwiseOr => evalBin .bitwiseOr a b
  | .bitwiseXor => evalBin .bitwiseXor a b

/-- The identity `I` of the operator at the width of `like` (the exclusive scan of the first lane). -/
def ReduceOp.identity (op : ReduceOp) (like : Scalar) : Res Scalar :=
  let mk (w : Nat) (inj : BitVec w → Scalar) : Res Scalar := .ok (inj (match op with
    | .iAdd | .uMax | .bitwiseOr | .bitwiseXor => 0
    | .iMul => 1
    | .uMin | .bitwiseAnd => BitVec.allOnes w))
  match like with
  | .u8 _ => mk 8 .u8
  | .u16 _ => mk 16 .u16
  | .u32 _ => mk 32 .u32
  | .u64 _ => mk 64 .u64
  | .poison => .ub .taintedPoison
  | _ => .ub .illTyped

/-- Left fold in ascending lane order. -/
def foldRes (f : Scalar → Scalar → Res Scalar) : Scalar → List Scalar → Res Scalar
  | acc, [] => .ok acc
  | acc, x :: xs => do foldRes f (← f acc x) xs

/-! ## Evaluation -/

section
variable {n : Nat}

/-- First operand of lane `j`. -/
def arg0 (args : Fin n → List Value) (j : Fin n) : Res Value :=
  Res.ofOption .illTyped (args j)[0]?

def scalar0 (args : Fin n → List Value) (j : Fin n) : Res Scalar := do (← arg0 args j).asScalar

def scalar1 (args : Fin n → List Value) (j : Fin n) : Res Scalar := do
  (← Res.ofOption .illTyped (args j)[1]?).asScalar

def collect {α : Type} (f : Fin n → Res α) : List (Fin n) → Res (List α)
  | [] => .ok []
  | j :: js => do
    let a ← f j
    let as ← collect f js
    .ok (a :: as)

end

/-- An undefined value of the type of `v`: every component is undefined. -/
def Value.undefinedLike : Value → Value
  | .scalar _ => .scalar .poison
  | .comp xs => .comp (xs.map fun _ => .poison)

/-- The operand lane `src` contributed, or an undefined value of the type of lane `i`'s own operand when `src` is
not an active lane of the subgroup: "If `Id` is an inactive invocation or is greater than or equal to the size of the
group, the resulting value is undefined." -/
def fromLane {n : Nat} (active : Fin n → Bool) (args : Fin n → List Value) (i : Fin n) (src : Nat) :
    Res Value :=
  if h : src < n then
    if active ⟨src, h⟩ then arg0 args ⟨src, h⟩ else do .ok (← arg0 args i).undefinedLike
  else do .ok (← arg0 args i).undefinedLike

/-- The value of the second operand, which "must be dynamically uniform", in the lanes `ls`. -/
def uniform1 {n : Nat} (args : Fin n → List Value) (ls : List (Fin n)) (i : Fin n) : Res Nat := do
  let k ← (← scalar1 args i).asIndex
  let ks ← collect (fun j => do (← scalar1 args j).asIndex) ls
  if ks.all (· == k) then .ok k else .ub .nonUniformOperand

/-- The result of lane `i`. -/
def groupEval {n : Nat} (op : GroupInstr) (active : Fin n → Bool) (args : Fin n → List Value)
    (i : Fin n) : Res Value :=
  let ls := lanes active
  match op with
  | .elect => .ok (.scalar (.bool (ls.head? == some i)))
  | .all => do
    let bs ← collect (fun j => do (← scalar0 args j).asBool) ls
    .ok (.scalar (.bool (bs.all id)))
  | .any => do
    let bs ← collect (fun j => do (← scalar0 args j).asBool) ls
    .ok (.scalar (.bool (bs.any id)))
  | .allEqual => do
    let xs ← collect (arg0 args) ls
    if xs.any (·.scalars.contains .poison) then .ub .taintedPoison
    else .ok (.scalar (.bool (xs.all fun x => xs.head? == some x)))
  | .ballot => do
    let bs ← collect (fun j => do .ok (j.val, ← (← scalar0 args j).asBool)) ls
    .ok (packBallot fun k => bs.contains (k, true))
  | .ballotBitCount g => do
    let .comp ws ← arg0 args i | .ub .illTyped
    let l ← ballotLanes ws n
    if g = .clusteredReduce then .ub .illTyped
    else .ok (.scalar (.u32 (BitVec.ofNat 32 (l.countP (participates g 0 i)))))
  | .ballotFindLSB => do
    let .comp ws ← arg0 args i | .ub .illTyped
    match (← ballotLanes ws n).head? with
    | some k => .ok (.scalar (.u32 (BitVec.ofNat 32 k)))
    -- "If none of the considered bits is set to 1, the resulting value is undefined."
    | none => .ok (.scalar .poison)
  | .ballotFindMSB => do
    let .comp ws ← arg0 args i | .ub .illTyped
    match (← ballotLanes ws n).getLast? with
    | some k => .ok (.scalar (.u32 (BitVec.ofNat 32 k)))
    | none => .ok (.scalar .poison)
  | .broadcastFirst => match ls.head? with
    | some j => arg0 args j
    | none => .ub .illTyped
  | .broadcast => do fromLane active args i (← uniform1 args ls i)
  | .quadBroadcast => do
    let k ← uniform1 args ls i
    if k < 4 then fromLane active args i (i.val / 4 * 4 + k) else do .ok (← arg0 args i).undefinedLike
  | .quadSwap d =>
    if d < 3 then fromLane active args i (i.val ^^^ (d + 1)) else .ub .illTyped
  | .shuffle => do fromLane active args i (← (← scalar1 args i).asU32).toNat
  | .shuffleXor => do fromLane active args i (i.val ^^^ (← (← scalar1 args i).asU32).toNat)
  | .shuffleUp => do
    let δ := (← (← scalar1 args i).asU32).toNat
    if δ ≤ i.val then fromLane active args i (i.val - δ) else do .ok (← arg0 args i).undefinedLike
  | .shuffleDown => do fromLane active args i (i.val + (← (← scalar1 args i).asU32).toNat)
  | .arith op g cluster =>
    if g = .clusteredReduce ∧ cluster = 0 then .ub .illTyped else do
    let e ← op.identity (← scalar0 args i)
    let xs ← collect (scalar0 args) (ls.filter fun j => participates g cluster i j)
    .ok (.scalar (← foldRes op.eval e xs))

theorem collect_ok {n : Nat} {α : Type} {f : Fin n → Res α} {g : Fin n → α} :
    ∀ {l : List (Fin n)}, (∀ j ∈ l, f j = .ok (g j)) → collect f l = .ok (l.map g)
  | [], _ => rfl
  | j :: js, h => by
    rw [collect, h j (by simp), collect_ok (l := js) fun k hk => h k (by simp [hk])]
    rfl

/-! ## Behaviour on partial masks

Lanes 1, 3 and 4 active, with operands `10 * lane`. -/

namespace Tests

def m : Fin 32 → Bool := maskActive 0b11010

/-- One `u32` operand per lane, and a second one. -/
def args (a b : Nat → Nat) (j : Fin 32) : List Value :=
  [.scalar (.u32 (BitVec.ofNat 32 (a j))), .scalar (.u32 (BitVec.ofNat 32 (b j)))]

def u (k : Nat) : Res Value := .ok (.scalar (.u32 (BitVec.ofNat 32 k)))

theorem elect_lowest : (lanes m).map (groupEval .elect m (args id id)) =
    [.ok (.scalar (.bool true)), .ok (.scalar (.bool false)), .ok (.scalar (.bool false))] := by
  decide +kernel

theorem scans :
    (lanes m).map (groupEval (.arith .iAdd .inclusiveScan) m (args (10 * ·) id)) = [u 10, u 40, u 80] ∧
    (lanes m).map (groupEval (.arith .iAdd .exclusiveScan) m (args (10 * ·) id)) = [u 0, u 10, u 40] ∧
    (lanes m).map (groupEval (.arith .iAdd .reduce) m (args (10 * ·) id)) = [u 80, u 80, u 80] ∧
    (lanes m).map (groupEval (.arith .uMin .exclusiveScan) m (args (10 * ·) id)) =
      [u 0xFFFFFFFF, u 10, u 10] ∧
    (lanes m).map (groupEval (.arith .iAdd .clusteredReduce 4) m (args (10 * ·) id)) =
      [u 40, u 40, u 40] := by
  decide +kernel

/-- Shuffling from an inactive lane yields poison, and using the result is undefined behaviour. -/
theorem shuffle_inactive :
    groupEval .shuffle m (args id fun _ => 2) 1 = .ok (.scalar .poison) ∧
    groupEval .shuffle m (args (10 * ·) fun _ => 3) 1 = u 30 ∧
    groupEval .shuffle m (args id fun _ => 32) 1 = .ok (.scalar .poison) ∧
    groupEval .shuffleXor m (args (10 * ·) fun _ => 2) 1 = u 30 ∧
    groupEval .shuffleUp m (args (10 * ·) fun _ => 1) 4 = u 30 ∧
    groupEval .shuffleUp m (args (10 * ·) fun _ => 2) 1 = .ok (.scalar .poison) ∧
    groupEval .shuffleDown m (args (10 * ·) fun _ => 1) 3 = u 40 := by
  decide +kernel

theorem ballots :
    groupEval .ballot m (fun j => [.scalar (.bool (j.val != 3))]) 1 =
      .ok (.comp [.u32 0b10010, .u32 0, .u32 0, .u32 0]) ∧
    groupEval (.ballotBitCount .inclusiveScan) m
      (fun _ => [.comp [.u32 0b10010, .u32 0, .u32 0, .u32 0]]) 3 = u 1 ∧
    groupEval .ballotFindLSB m (fun _ => [.comp [.u32 0b10010, .u32 0, .u32 0, .u32 0]]) 3 = u 1 ∧
    -- an empty ballot has no lowest bit
    groupEval .ballotFindLSB m (fun _ => [.comp [.u32 0, .u32 0, .u32 0, .u32 0]]) 3 =
      .ok (.scalar .poison) := by
  decide +kernel

/-- Broadcasting from an active lane, from an inactive one, and with an id that is not uniform. -/
theorem broadcasts :
    (lanes m).map (groupEval .broadcast m (args (10 * ·) fun _ => 3)) = [u 30, u 30, u 30] ∧
    (lanes m).map (groupEval .broadcast m (args (10 * ·) fun _ => 2)) =
      List.replicate 3 (.ok (.scalar .poison)) ∧
    (lanes m).map (groupEval .broadcast m (args (10 * ·) id)) =
      List.replicate 3 (.ub .nonUniformOperand) := by
  decide +kernel

/-- Operands of a vector type: equality compares all components, a poison component taints it, and an inactive source
gives a vector of undefined components. -/
theorem vectors :
    groupEval .allEqual m (fun _ => [.comp [.u32 1, .u32 2]]) 1 = .ok (.scalar (.bool true)) ∧
    groupEval .allEqual m (fun j => [.comp [.u32 1, .u32 (BitVec.ofNat 32 j.val)]]) 1 = .ok (.scalar (.bool false)) ∧
    groupEval .allEqual m (fun _ => [.comp [.u32 1, .poison]]) 1 = .ub .taintedPoison ∧
    groupEval .shuffle m (fun _ => [.comp [.u32 1, .u32 2], .scalar (.u32 2)]) 1 = .ok (.comp [.poison, .poison]) := by
  decide +kernel

/-- Lanes 1 and 3 share quad 0, lane 4 is alone in quad 1. -/
theorem quads :
    (lanes m).map (groupEval .quadBroadcast m (args (10 * ·) fun _ => 3)) =
      [u 30, u 30, .ok (.scalar .poison)] ∧
    (lanes m).map (groupEval .quadBroadcast m (args (10 * ·) fun _ => 0)) =
      [.ok (.scalar .poison), .ok (.scalar .poison), u 40] ∧
    (List.finRange 8).map (groupEval (.quadSwap 0) (fun _ : Fin 8 => true)
      fun j => [.scalar (.u32 (BitVec.ofNat 32 j.val))]) = [1, 0, 3, 2, 5, 4, 7, 6].map u ∧
    (List.finRange 8).map (groupEval (.quadSwap 1) (fun _ : Fin 8 => true)
      fun j => [.scalar (.u32 (BitVec.ofNat 32 j.val))]) = [2, 3, 0, 1, 6, 7, 4, 5].map u ∧
    (List.finRange 8).map (groupEval (.quadSwap 2) (fun _ : Fin 8 => true)
      fun j => [.scalar (.u32 (BitVec.ofNat 32 j.val))]) = [3, 2, 1, 0, 7, 6, 5, 4].map u ∧
    (lanes m).map (groupEval (.quadSwap 1) m (args (10 * ·) id)) =
      [u 30, u 10, .ok (.scalar .poison)] := by
  decide +kernel

end Tests

#leanspv_verify_axioms getLsbD_packBits
#leanspv_verify_axioms ballotLanes_words
#leanspv_verify_axioms Tests.elect_lowest
#leanspv_verify_axioms Tests.scans
#leanspv_verify_axioms Tests.shuffle_inactive
#leanspv_verify_axioms Tests.ballots
#leanspv_verify_axioms Tests.broadcasts
#leanspv_verify_axioms Tests.vectors
#leanspv_verify_axioms Tests.quads

end LeanSpv.Simt
