import LeanSpv.Simt.Outline
import LeanSpv.Cfg.StructuredCfg

/-!
# A Wave32 bin-depletion kernel (`LeanSpv.Examples.Wave32BinPrefix`)

Lane `i` handles price bin `i`: it converts an input amount `dx i` at the Q0.32 price `px i` into an
output `dy i = ⌊dx i * px i / 2^32⌋`. The bins draw on one reserve in order, and the first bin whose
cumulative demand exceeds the reserve stops the batch. Sequentially that is a loop with a running
balance (`seqRun`); the kernel does it with one subgroup scan and one ballot.

```glsl
uint  dy  = mulhi(dx[lane], px[lane]);              // OpUMulExtended, member 1
uint64_t cum = subgroupInclusiveAdd(uint64_t(dy));
bool  dep = cum > uint64_t(reserve);
uvec4 bal = subgroupBallot(dep);
uint  istar = 32;
if (subgroupAny(dep)) istar = subgroupBallotFindLSB(bal);
if (lane < istar) balance[lane] = uint(uint64_t(reserve) - cum);
first[lane] = istar;
```

For **all** `dx`, `px` and `reserve`, under **every** policy, `SSO` (the weakest direct model)
included:

* `binPrefix_safe`: no execution has undefined behaviour;
* `binPrefix_final`: every completed execution writes `istar` to all of `first` and exactly the
  balances `reserve - Σ_{j ≤ i} dy j` for `i < istar`, leaving the other balances untouched;
* `istar_first`: `istar` is the least bin whose prefix sum exceeds the reserve, `32` if none does;
* `istar_eq_seqRun`, `balance_eq_seqRun`: these are the results of the sequential loop;
* `binPrefix_total`: `SSO` executions neither deadlock nor run forever, so completed ones exist.

Two details are load-bearing. The scan is 64 bits wide: 32 amounts below `2^32` can sum past `2^32`,
and `u32_scan_misses_depletion` exhibits inputs on which a 32-bit scan wraps and overlooks a depleted
bin. And `OpGroupNonUniformBallotFindLSB` of an empty ballot is undefined, so it is guarded by
`subgroupAny`.
-/

namespace LeanSpv.Examples.Wave32BinPrefix

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt

/-! ## The kernel -/

def acc : Access := {}

def prog : Prog := ⟨[
  { label := 100, merge := .selectionMerge 102, term := .branchCond 33 101 102,
    body := [
      .accessChain 20 2 1, .load 21 20 acc,                    -- dx[lane]
      .accessChain 22 3 1, .load 23 22 acc,                    -- px[lane]
      .uMulExtended 24 21 23, .compositeExtract 25 24 1,       -- dy
      .un 26 (.uConvert .u64) 25,
      .accessChain 27 4 8, .load 28 27 acc,                    -- reserve
      .un 29 (.uConvert .u64) 28,
      .group 30 (.arith .iAdd .inclusiveScan) [26],            -- cum
      .bin 31 .uGreaterThan 30 29,                             -- dep
      .group 32 .ballot [31],
      .group 33 .any [31]] },
  { label := 101, term := .branch 102, body := [.group 34 .ballotFindLSB [32]] },
  { label := 102, merge := .selectionMerge 104, term := .branchCond 36 103 104,
    phis := [⟨35, [(34, 101), (7, 100)]⟩],                     -- istar
    body := [.bin 36 .uLessThan 1 35] },
  { label := 103, term := .branch 104,
    body := [.bin 37 .iSub 29 30, .un 38 (.uConvert .u32) 37, .accessChain 39 5 1,
      .store 39 38 acc] },
  { label := 104, term := .return_,
    body := [.accessChain 40 6 1, .store 40 35 acc] }]⟩

theorem prog_valid : StructurallyValid prog := checkStructuredCfg_sound _ (by decide +kernel)

def ptr (b : Nat) : Scalar := .ptr ⟨.storageBuffer, b, 0, .u32⟩

/-- Preloaded: `1` = `SubgroupLocalInvocationId`, `2`–`6` = the buffers, `7` = 32, `8` = 0. -/
def regs (t : Fin 32) : List (Id × Value) :=
  [(1, .scalar (.u32 (BitVec.ofNat 32 t.val))), (2, .scalar (ptr 0)), (3, .scalar (ptr 1)),
    (4, .scalar (ptr 2)), (5, .scalar (ptr 3)), (6, .scalar (ptr 4)), (7, .scalar (.u32 32)),
    (8, .scalar (.u32 0))]

def cell (v : UInt32) : Option (BitVec 64) := some (v.toBitVec.setWidth 64)

/-- The kernel's inputs, and the arbitrary prior contents of its two output buffers. -/
structure Input where
  dx : Fin 32 → UInt32
  px : Fin 32 → UInt32
  reserve : UInt32
  balance₀ : Fin 32 → Option (BitVec 64)
  first₀ : Fin 32 → Option (BitVec 64)

def mem (I : Input) (balance first : Fin 32 → Option (BitVec 64)) : Mem :=
  [.ofWords .storageBuffer 0 .u32 (List.ofFn fun i => cell (I.dx i)),
    .ofWords .storageBuffer 1 .u32 (List.ofFn fun i => cell (I.px i)),
    .ofWords .storageBuffer 2 .u32 [cell I.reserve],
    .ofWords .storageBuffer 3 .u32 (List.ofFn balance),
    .ofWords .storageBuffer 4 .u32 (List.ofFn first)]

/-- All 32 lanes at the entry block. -/
def start (I : Input) : State 32 := init prog (fun _ => true) regs (mem I I.balance₀ I.first₀)

/-! ## The specification -/

/-- Output of bin `i`. -/
def dy (I : Input) (i : Fin 32) : Nat := (I.dx i).toNat * (I.px i).toNat / 2 ^ 32

/-- `Σ_{j ≤ i} dy j`, as a natural number. -/
def prefixSum (I : Input) (i : Fin 32) : Nat :=
  (((List.finRange 32).filter fun j => decide (j ≤ i)).map (dy I)).sum

/-- The first bin whose prefix sum exceeds the reserve; 32 if there is none. -/
def istar (I : Input) : Nat :=
  (((List.finRange 32).find? fun i => decide (I.reserve.toNat < prefixSum I i)).map Fin.val).getD 32

/-- The sequential loop: draw each bin on the running balance until one does not fit; the balances
after each committed bin. -/
def seqRun : Nat → List Nat → List Nat
  | _, [] => []
  | bal, d :: ds => if d ≤ bal then (bal - d) :: seqRun (bal - d) ds else []

/-- Final contents of `balance`. -/
def balances (I : Input) (i : Fin 32) : Option (BitVec 64) :=
  if i.val < istar I then some (BitVec.ofNat 64 (I.reserve.toNat - prefixSum I i)) else I.balance₀ i

theorem istar_le (I : Input) : istar I ≤ 32 := by
  unfold istar
  cases h : (List.finRange 32).find? fun i => decide (I.reserve.toNat < prefixSum I i) with
  | none => simp
  | some i => simp

/-- `istar` is the exact first depletion index. -/
theorem istar_first (I : Input) :
    (∀ i : Fin 32, i.val < istar I → prefixSum I i ≤ I.reserve.toNat) ∧
    (∀ i : Fin 32, i.val = istar I → I.reserve.toNat < prefixSum I i) := by
  have hsorted : (List.finRange 32).Pairwise (· < ·) := by decide
  unfold istar
  cases h : (List.finRange 32).find? fun i => decide (I.reserve.toNat < prefixSum I i) with
  | none =>
    simp only [List.find?_eq_none, List.mem_finRange, decide_eq_true_eq, Nat.not_lt,
      forall_const] at h
    exact ⟨fun i _ => h i, fun i hi => absurd hi (Nat.ne_of_lt i.isLt)⟩
  | some k =>
    obtain ⟨hk, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.mp h
    simp only [Option.map_some, Option.getD_some]
    constructor
    · intro i hi
      have hmem : i ∈ as ++ k :: bs := hl ▸ List.mem_finRange i
      rcases List.mem_append.mp hmem with hm | hm
      · simpa using has i hm
      · exfalso
        rw [hl] at hsorted
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have := (List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 i hm
          have : k.val < i.val := this
          omega
    · intro i hi
      have : i = k := Fin.ext hi
      subst this; simpa using hk

/-! ## Values computed by the lanes -/

section
variable (I : Input)

def lane32 (t : Fin 32) : BitVec 32 := BitVec.ofNat 32 t.val
/-- A loaded `uint`. -/
def ld (v : UInt32) : BitVec 32 := (v.toBitVec.setWidth 64).setWidth 32
def prod (t : Fin 32) : BitVec 64 := (ld (I.dx t)).setWidth 64 * (ld (I.px t)).setWidth 64
def dyV (t : Fin 32) : BitVec 32 := (prod I t >>> 32).setWidth 32
def res64 : BitVec 64 := (ld I.reserve).setWidth 64
def scanned (t : Fin 32) : List (BitVec 64) :=
  ((lanes fun _ : Fin 32 => true).filter fun j => participates .inclusiveScan 0 t.val j.val).map
    fun j => (dyV I j).setWidth 64
def cum (t : Fin 32) : BitVec 64 := (scanned I t).foldl (· + ·) 0
def dep (t : Fin 32) : Bool := (res64 I).ult (cum I t)
def ballotP (k : Nat) : Bool :=
  ((lanes fun _ : Fin 32 => true).map fun j => (j.val, dep I j)).contains (k, true)

theorem lane32_toNat (t : Fin 32) : (lane32 t).toNat = t.val := by
  simp only [lane32, BitVec.toNat_ofNat]; omega

theorem ld_toNat (v : UInt32) : (ld v).toNat = v.toNat := by
  have := v.toBitVec.isLt
  simp only [ld, BitVec.toNat_setWidth, UInt32.toNat_toBitVec] at *; omega

theorem dy_lt (t : Fin 32) : dy I t < 2 ^ 32 := by
  have h1 := (I.dx t).toNat_lt
  have h2 := (I.px t).toNat_lt
  have := Nat.mul_le_mul (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
  unfold dy; omega

theorem dyV_toNat (t : Fin 32) : (dyV I t).toNat = dy I t := by
  have h1 := (I.dx t).toNat_lt
  have h2 := (I.px t).toNat_lt
  have h3 := Nat.mul_le_mul (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
  have h4 := dy_lt I t
  simp only [dyV, prod, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, ld_toNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := (I.dx t).toNat) (by omega),
    Nat.mod_eq_of_lt (a := (I.px t).toNat) (by omega),
    Nat.mod_eq_of_lt (a := (I.dx t).toNat * (I.px t).toNat) (by omega)]
  exact Nat.mod_eq_of_lt h4

theorem res64_toNat : (res64 I).toNat = I.reserve.toNat := by
  have := I.reserve.toNat_lt
  simp only [res64, BitVec.toNat_setWidth, ld_toNat]; omega

/-- A 64-bit fold of at most 32 summands below `2^32` is exact. -/
theorem foldl_toNat : ∀ (l : List (BitVec 64)) (a : BitVec 64), (∀ x ∈ l, x.toNat < 2 ^ 32) →
    a.toNat + 2 ^ 32 * l.length < 2 ^ 64 →
    (l.foldl (· + ·) a).toNat = a.toNat + (l.map BitVec.toNat).sum
  | [], a, _, _ => by simp
  | x :: l, a, hx, hl => by
    have h1 := hx x (by simp)
    simp only [List.length_cons] at hl
    have h2 : (a + x).toNat = a.toNat + x.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [List.foldl_cons, foldl_toNat l (a + x) (fun y hy => hx y (by simp [hy])) (by omega), h2]
    simp only [List.map_cons, List.sum_cons]; omega

theorem cum_toNat (t : Fin 32) : (cum I t).toNat = prefixSum I t := by
  have hlen : (scanned I t).length ≤ 32 := by
    simp only [scanned, List.length_map]
    refine Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filter_le _ _) ?_)
    simp
  have hdy : ∀ j, ((dyV I j).setWidth 64).toNat = dy I j := fun j => by
    have := dy_lt I j
    simp only [BitVec.toNat_setWidth, dyV_toNat]; omega
  have hx : ∀ x ∈ scanned I t, x.toNat < 2 ^ 32 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rw [hdy]; exact dy_lt I j
  rw [cum, foldl_toNat _ _ hx (by show 0 + _ < _; omega), show (0 : BitVec 64).toNat = 0 from rfl,
    Nat.zero_add, scanned, List.map_map,
    show (BitVec.toNat ∘ fun j => (dyV I j).setWidth 64) = dy I from funext hdy, prefixSum]
  have hall : (List.finRange 32).filter (fun _ => true) = List.finRange 32 := by decide
  simp only [lanes, participates, hall, Fin.le_def]

theorem dep_iff (t : Fin 32) : dep I t = decide (I.reserve.toNat < prefixSum I t) := by
  simp only [dep, BitVec.ult, cum_toNat, res64_toNat]

/-! ## Subgroup operations of the kernel -/

theorem foldRes_u64 : ∀ (l : List (BitVec 64)) (a : BitVec 64),
    foldRes (ReduceOp.eval .iAdd) (.u64 a) (l.map .u64) = .ok (.u64 (l.foldl (· + ·) a))
  | [], _ => rfl
  | x :: l, a => foldRes_u64 l (a + x)

theorem eval_scan (t : Fin 32) :
    groupEval (.arith .iAdd .inclusiveScan) (fun _ => true)
      (fun j => [.scalar (.u64 ((dyV I j).setWidth 64))]) t = .ok (.scalar (.u64 (cum I t))) := by
  have h : ∀ l : List (Fin 32), collect (scalar0 fun j : Fin 32 =>
      [.scalar (.u64 ((dyV I j).setWidth 64))]) l =
      .ok ((l.map fun j => (dyV I j).setWidth 64).map .u64) := by
    intro l
    rw [List.map_map]
    exact collect_ok (g := fun j => Scalar.u64 ((dyV I j).setWidth 64)) fun _ _ => rfl
  simp only [groupEval, h, scalar0, arg0, ReduceOp.identity, Value.asScalar, Res.ok_bind,
    List.getElem?_cons_zero, Res.ofOption_some, foldRes_u64]
  rfl

theorem collect_dep (l : List (Fin 32)) : collect (fun j => do
    (← scalar0 (fun j : Fin 32 => [.scalar (.bool (dep I j))]) j).asBool) l =
      .ok (l.map (dep I)) := collect_ok fun _ _ => rfl

theorem eval_any (t : Fin 32) :
    groupEval .any (fun _ => true) (fun j => [.scalar (.bool (dep I j))]) t =
      .ok (.scalar (.bool (((lanes fun _ : Fin 32 => true).map (dep I)).any id))) := by
  simp only [groupEval, collect_dep, Res.ok_bind]

theorem eval_ballot (t : Fin 32) :
    groupEval .ballot (fun _ => true) (fun j => [.scalar (.bool (dep I j))]) t =
      .ok (packBallot (ballotP I)) := by
  have h : ∀ l : List (Fin 32), collect (fun j => (do
      .ok (j.val, ← (← scalar0 (fun j : Fin 32 => [.scalar (.bool (dep I j))]) j).asBool) :
        Res (Nat × Bool))) l = .ok (l.map fun j => (j.val, dep I j)) :=
    fun l => collect_ok fun _ _ => rfl
  simp only [groupEval, h, Res.ok_bind]
  rfl

theorem ballotP_iff (k : Nat) (h : k < 32) : ballotP I k = dep I ⟨k, h⟩ := by
  rw [Bool.eq_iff_iff]
  simp only [ballotP, List.contains_iff_mem, List.mem_map, mem_lanes, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨j, rfl, hj⟩; exact hj
  · intro hd; exact ⟨⟨k, h⟩, rfl, hd⟩

/-- The set bits of the ballot start at `istar`. -/
theorem ballot_head : ((List.range 32).filter (ballotP I)).head? =
    if istar I < 32 then some (istar I) else none := by
  have h : (List.range 32).filter (ballotP I) =
      ((List.finRange 32).filter fun i => decide (I.reserve.toNat < prefixSum I i)).map Fin.val := by
    rw [show List.range 32 = (List.finRange 32).map Fin.val by decide, List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    simp only [Function.comp, ballotP_iff I i.val i.isLt, dep_iff]
  rw [h, List.head?_map, List.head?_filter]
  unfold istar
  cases hf : (List.finRange 32).find? fun i => decide (I.reserve.toNat < prefixSum I i) with
  | none => simp
  | some i => simp

theorem any_iff : ((lanes fun _ : Fin 32 => true).map (dep I)).any id = decide (istar I < 32) := by
  have h1 := ballot_head I
  rw [Bool.eq_iff_iff]
  simp only [List.any_map, List.any_eq_true, mem_lanes, true_and, decide_eq_true_eq, Function.comp,
    id]
  constructor
  · rintro ⟨i, hi⟩
    refine Classical.byContradiction fun hn => ?_
    rw [ite_eq_right hn, List.head?_eq_none_iff, List.filter_eq_nil_iff] at h1
    exact h1 i.val (List.mem_range.mpr i.isLt) (by rw [ballotP_iff I i.val i.isLt]; exact hi)
  · intro hlt
    rw [ite_eq_left hlt] at h1
    have := List.mem_of_head? h1
    obtain ⟨hr, hp⟩ := List.mem_filter.mp this
    exact ⟨⟨istar I, hlt⟩, by rw [← ballotP_iff]; exact hp⟩

theorem eval_lsb (h : istar I < 32) (t : Fin 32) :
    groupEval .ballotFindLSB (fun _ => true) (fun _ => [packBallot (ballotP I)]) t =
      .ok (.scalar (.u32 (BitVec.ofNat 32 (istar I)))) := by
  simp only [groupEval, arg0, packBallot, List.getElem?_cons_zero, Res.ofOption_some, Res.ok_bind,
    ballotLanes_words (ballotP I) 32 (by decide), ballot_head, ite_eq_left h]

/-! ## The outline -/

/-- Registers of a lane, newest first. `a`: some bin is depleted; `c`: this lane commits. The
`FindLSB` result exists only when `a`. -/
def full (a c : Bool) (is : BitVec 32) (t : Fin 32) : List (Id × Value) :=
  (40, .scalar (.ptr ⟨.storageBuffer, 4, 0 + 4 * (lane32 t).toNat, .u32⟩)) ::
  ((if c then [(39, .scalar (.ptr ⟨.storageBuffer, 3, 0 + 4 * (lane32 t).toNat, .u32⟩)),
      (38, .scalar (.u32 ((res64 I - cum I t).setWidth 32))),
      (37, .scalar (.u64 (res64 I - cum I t)))] else []) ++
  ((36, .scalar (.bool c)) :: (35, .scalar (.u32 is)) ::
  ((if a then [(34, .scalar (.u32 is))] else []) ++
  [(33, .scalar (.bool a)), (32, packBallot (ballotP I)), (31, .scalar (.bool (dep I t))),
    (30, .scalar (.u64 (cum I t))), (29, .scalar (.u64 (res64 I))),
    (28, .scalar (.u32 (ld I.reserve))),
    (27, .scalar (.ptr ⟨.storageBuffer, 2, 0 + 4 * (0 : BitVec 32).toNat, .u32⟩)),
    (26, .scalar (.u64 ((dyV I t).setWidth 64))), (25, .scalar (.u32 (dyV I t))),
    (24, .comp [.u32 ((prod I t).setWidth 32), .u32 (dyV I t)]),
    (23, .scalar (.u32 (ld (I.px t)))),
    (22, .scalar (.ptr ⟨.storageBuffer, 1, 0 + 4 * (lane32 t).toNat, .u32⟩)),
    (21, .scalar (.u32 (ld (I.dx t)))),
    (20, .scalar (.ptr ⟨.storageBuffer, 0, 0 + 4 * (lane32 t).toNat, .u32⟩))] ++ regs t)))

def rows (a c : Bool) : List Row :=
  walk prog (fun b => if b = 100 then a else c) 40 { dyn := .entry 100, regs := 8 }
def row (a c : Bool) (k : Nat) : Row := (rows a c)[k]?.getD { dyn := .entry 0, regs := 0 }

/-- Steps of a lane; the steps that store to `balance` and `first`; the collectives. -/
def len (a c : Bool) : Nat := (if a then 26 else 23) + (if c then 6 else 0)
def kBal (a : Bool) : Nat := if a then 26 else 23
def kFirst (a c : Bool) : Nat := len a c - 2
def colls (a : Bool) : List Nat := if a then [11, 13, 14, 17] else [11, 13, 14]

/-- Does some bin deplete the reserve? Does lane `t` commit? -/
def anyDep : Bool := decide (istar I < 32)
def commits (t : Fin 32) : Bool := decide (t.val < istar I)

/-- State of lane `t` after `k` steps, given the two branch outcomes and the value of `istar`. -/
def trOf (a c : Bool) (is : BitVec 32) (t : Fin 32) (k : Nat) : Thread :=
  (row a c k).thread (full I a c is t)

def tr (t : Fin 32) (k : Nat) : Thread :=
  trOf I (anyDep I) (commits I t) (BitVec.ofNat 32 (istar I)) t k

def balAt (k : Fin 32 → Nat) (i : Fin 32) : Option (BitVec 64) :=
  if commits I i = true ∧ kBal (anyDep I) < k i then
    some (((res64 I - cum I i).setWidth 32).setWidth 64) else I.balance₀ i
def firstAt (k : Fin 32 → Nat) (i : Fin 32) : Option (BitVec 64) :=
  if kFirst (anyDep I) (commits I i) < k i then
    some ((BitVec.ofNat 32 (istar I)).setWidth 64) else I.first₀ i

theorem commits_eq (t : Fin 32) :
    (lane32 t).ult (BitVec.ofNat 32 (istar I)) = commits I t := by
  have := istar_le I
  simp only [BitVec.ult, lane32_toNat, commits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem read_dx {b f : Fin 32 → Option (BitVec 64)} (t : Fin 32) :
    (mem I b f).read ⟨.storageBuffer, 0, 0 + 4 * (lane32 t).toNat, .u32⟩ =
      .ok ((I.dx t).toBitVec.setWidth 64) :=
  read_ofFn (i := t) (f := fun i => cell (I.dx i)) rfl
    (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add]) rfl (ElemTy.trunc_u32 _)

theorem read_px {b f : Fin 32 → Option (BitVec 64)} (t : Fin 32) :
    (mem I b f).read ⟨.storageBuffer, 1, 0 + 4 * (lane32 t).toNat, .u32⟩ =
      .ok ((I.px t).toBitVec.setWidth 64) :=
  read_ofFn (i := t) (f := fun i => cell (I.px i)) rfl
    (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add]) rfl (ElemTy.trunc_u32 _)

theorem read_reserve {b f : Fin 32 → Option (BitVec 64)} :
    (mem I b f).read ⟨.storageBuffer, 2, 0 + 4 * (0 : BitVec 32).toNat, .u32⟩ =
      .ok (I.reserve.toBitVec.setWidth 64) := by
  rw [Mem.read_ofWords (i := 0) (cells := [cell I.reserve]) (v := I.reserve.toBitVec.setWidth 64)
    rfl rfl rfl]
  exact congrArg _ (ElemTy.trunc_u32 _)

theorem write_bal {b b' f : Fin 32 → Option (BitVec 64)} (t : Fin 32) (v : BitVec 64)
    (hb : (fun j => if j = t then some v else b j) = b') :
    (mem I b f).write ⟨.storageBuffer, 3, 0 + 4 * (lane32 t).toNat, .u32⟩ v =
      .ok (mem I b' f) := by
  rw [write_ofFn (i := t) (f := b) rfl (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add])]
  show Res.ok [_, _, _, (Buffer.ofWords .storageBuffer 3 .u32 (List.ofFn b)).store _ .u32 v, _] = _
  rw [store_ofFn (i := t) (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add]), hb]; rfl

theorem write_first {b f f' : Fin 32 → Option (BitVec 64)} (t : Fin 32) (v : BitVec 64)
    (hf : (fun j => if j = t then some v else f j) = f') :
    (mem I b f).write ⟨.storageBuffer, 4, 0 + 4 * (lane32 t).toNat, .u32⟩ v =
      .ok (mem I b f') := by
  rw [write_ofFn (i := t) (f := f) rfl (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add])]
  show Res.ok [_, _, _, _, (Buffer.ofWords .storageBuffer 4 .u32 (List.ofFn f)).store _ .u32 v] = _
  rw [store_ofFn (i := t) (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add]), hf]; rfl

theorem balAt_bump {k : Fin 32 → Nat} {t : Fin 32}
    (h : commits I t = true → k t ≠ kBal (anyDep I)) : balAt I (bump k t) = balAt I k := by
  funext i
  by_cases hi : i = t
  · subst hi
    cases hc : commits I i
    · simp [balAt, hc]
    · simp only [balAt, lt_bump (h hc)]
  · simp [balAt, bump, hi]

theorem firstAt_bump {k : Fin 32 → Nat} {t : Fin 32}
    (h : k t ≠ kFirst (anyDep I) (commits I t)) : firstAt I (bump k t) = firstAt I k := by
  funext i
  by_cases hi : i = t
  · subst hi; simp only [firstAt, lt_bump h]
  · simp [firstAt, bump, hi]

theorem balAt_store {k : Fin 32 → Nat} {t : Fin 32} (hc : commits I t = true)
    (h : k t = kBal (anyDep I)) :
    (fun j => if j = t then some (((res64 I - cum I t).setWidth 32).setWidth 64) else balAt I k j) =
      balAt I (bump k t) := by
  funext i
  by_cases hi : i = t
  · subst hi; simp [balAt, bump, hc, h]
  · simp [balAt, bump, hi]

theorem firstAt_store {k : Fin 32 → Nat} {t : Fin 32}
    (h : k t = kFirst (anyDep I) (commits I t)) :
    (fun j => if j = t then some ((BitVec.ofNat 32 (istar I)).setWidth 64) else firstAt I k j) =
      firstAt I (bump k t) := by
  funext i
  by_cases hi : i = t
  · subst hi; simp [firstAt, bump, h]
  · simp [firstAt, bump, hi]

/-- What a non-collective step needs to know about memory before (`m`) and after (`m'`) it. -/
structure StepMem (a c : Bool) (is : BitVec 32) (t : Fin 32) (j : Nat) (m m' : Mem) : Prop where
  dx : m.read ⟨.storageBuffer, 0, 0 + 4 * (lane32 t).toNat, .u32⟩ =
    .ok ((I.dx t).toBitVec.setWidth 64)
  px : m.read ⟨.storageBuffer, 1, 0 + 4 * (lane32 t).toNat, .u32⟩ =
    .ok ((I.px t).toBitVec.setWidth 64)
  res : m.read ⟨.storageBuffer, 2, 0 + 4 * (0 : BitVec 32).toNat, .u32⟩ =
    .ok (I.reserve.toBitVec.setWidth 64)
  bal : c = true → j = kBal a → m.write ⟨.storageBuffer, 3, 0 + 4 * (lane32 t).toNat, .u32⟩
    (((res64 I - cum I t).setWidth 32).setWidth 64) = .ok m'
  fst : j = kFirst a c → m.write ⟨.storageBuffer, 4, 0 + 4 * (lane32 t).toNat, .u32⟩
    (is.setWidth 64) = .ok m'
  stay : (c = true → j ≠ kBal a) → j ≠ kFirst a c → m = m'

/-- The step from `j`, with the branch outcomes as parameters. -/
def StepOk (a c : Bool) (is : BitVec 32) (t : Fin 32) (j : Nat) (rv : Oracle) (m m' : Mem) :
    Prop :=
  ∃ th m'' ev, laneExec prog .sc rv (trOf I a c is t j) m = .ok (th, m'', ev) ∧
    bumpPo th ev = trOf I a c is t (j + 1) ∧ m'' = m'

theorem step_ac (is : BitVec 32) (t : Fin 32) (j : Nat) (rv : Oracle) {m m' : Mem}
    (hcm : (lane32 t).ult is = true) (h : StepMem I true true is t j m m') (hlt : j < 32)
    (hc : j ∉ colls true) : StepOk I true true is t j rv m m' := by
  match j, hlt, hc, h with
  | 0, _, _, h | 1, _, _, h | 3, _, _, h | 5, _, _, h | 6, _, _, h | 7, _, _, h | 8, _, _, h
    | 10, _, _, h | 12, _, _, h | 15, _, _, h | 16, _, _, h | 18, _, _, h | 19, _, _, h
    | 21, _, _, h | 22, _, _, h | 23, _, _, h | 24, _, _, h | 25, _, _, h | 27, _, _, h
    | 28, _, _, h | 29, _, _, h | 31, _, _, h =>
    exact ⟨_, _, _, rfl, rfl, h.stay (by decide) (by decide)⟩
  | 2, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.dx, rfl, h.stay (by decide) (by decide)⟩
  | 4, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.px, rfl, h.stay (by decide) (by decide)⟩
  | 9, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.res, rfl, h.stay (by decide) (by decide)⟩
  | 20, _, _, h =>
    have hv : Value.bin .uLessThan (.scalar (.u32 (lane32 t))) (.scalar (.u32 is)) =
        .ok (.scalar (.bool true)) := by rw [← hcm]; rfl
    exact ⟨_, _, _, laneExec_bin rfl rfl rfl hv, rfl, h.stay (by decide) (by decide)⟩
  | 26, _, _, h => exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (h.bal rfl rfl), rfl, rfl⟩
  | 30, _, _, h => exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (h.fst rfl), rfl, rfl⟩
  | 11, _, hc, _ | 13, _, hc, _ | 14, _, hc, _ | 17, _, hc, _ => exact absurd (by decide) hc
  | j + 32, hlt, _, _ => omega

theorem step_an (is : BitVec 32) (t : Fin 32) (j : Nat) (rv : Oracle) {m m' : Mem}
    (hcm : (lane32 t).ult is = false) (h : StepMem I true false is t j m m') (hlt : j < 26)
    (hc : j ∉ colls true) : StepOk I true false is t j rv m m' := by
  match j, hlt, hc, h with
  | 0, _, _, h | 1, _, _, h | 3, _, _, h | 5, _, _, h | 6, _, _, h | 7, _, _, h | 8, _, _, h
    | 10, _, _, h | 12, _, _, h | 15, _, _, h | 16, _, _, h | 18, _, _, h | 19, _, _, h
    | 21, _, _, h | 22, _, _, h | 23, _, _, h | 25, _, _, h =>
    exact ⟨_, _, _, rfl, rfl, h.stay (by decide) (by decide)⟩
  | 2, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.dx, rfl, h.stay (by decide) (by decide)⟩
  | 4, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.px, rfl, h.stay (by decide) (by decide)⟩
  | 9, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.res, rfl, h.stay (by decide) (by decide)⟩
  | 20, _, _, h =>
    have hv : Value.bin .uLessThan (.scalar (.u32 (lane32 t))) (.scalar (.u32 is)) =
        .ok (.scalar (.bool false)) := by rw [← hcm]; rfl
    exact ⟨_, _, _, laneExec_bin rfl rfl rfl hv, rfl, h.stay (by decide) (by decide)⟩
  | 24, _, _, h => exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (h.fst rfl), rfl, rfl⟩
  | 11, _, hc, _ | 13, _, hc, _ | 14, _, hc, _ | 17, _, hc, _ => exact absurd (by decide) hc
  | j + 26, hlt, _, _ => omega

theorem step_nc  (t : Fin 32) (j : Nat) (rv : Oracle) {m m' : Mem}
    (hcm : (lane32 t).ult 32 = true) (h : StepMem I false true 32 t j m m') (hlt : j < 29)
    (hc : j ∉ colls false) : StepOk I false true 32 t j rv m m' := by
  match j, hlt, hc, h with
  | 0, _, _, h | 1, _, _, h | 3, _, _, h | 5, _, _, h | 6, _, _, h | 7, _, _, h | 8, _, _, h
    | 10, _, _, h | 12, _, _, h | 15, _, _, h | 16, _, _, h | 18, _, _, h | 19, _, _, h
    | 20, _, _, h | 21, _, _, h | 22, _, _, h | 24, _, _, h | 25, _, _, h | 26, _, _, h
    | 28, _, _, h =>
    exact ⟨_, _, _, rfl, rfl, h.stay (by decide) (by decide)⟩
  | 2, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.dx, rfl, h.stay (by decide) (by decide)⟩
  | 4, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.px, rfl, h.stay (by decide) (by decide)⟩
  | 9, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.res, rfl, h.stay (by decide) (by decide)⟩
  | 17, _, _, h =>
    have hv : Value.bin .uLessThan (.scalar (.u32 (lane32 t))) (.scalar (.u32 32)) =
        .ok (.scalar (.bool true)) := by rw [← hcm]; rfl
    exact ⟨_, _, _, laneExec_bin rfl rfl rfl hv, rfl, h.stay (by decide) (by decide)⟩
  | 23, _, _, h => exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (h.bal rfl rfl), rfl, rfl⟩
  | 27, _, _, h => exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (h.fst rfl), rfl, rfl⟩
  | 11, _, hc, _ | 13, _, hc, _ | 14, _, hc, _ => exact absurd (by decide) hc
  | j + 29, hlt, _, _ => omega

theorem step_nn  (t : Fin 32) (j : Nat) (rv : Oracle) {m m' : Mem}
    (hcm : (lane32 t).ult 32 = false) (h : StepMem I false false 32 t j m m') (hlt : j < 23)
    (hc : j ∉ colls false) : StepOk I false false 32 t j rv m m' := by
  match j, hlt, hc, h with
  | 0, _, _, h | 1, _, _, h | 3, _, _, h | 5, _, _, h | 6, _, _, h | 7, _, _, h | 8, _, _, h
    | 10, _, _, h | 12, _, _, h | 15, _, _, h | 16, _, _, h | 18, _, _, h | 19, _, _, h
    | 20, _, _, h | 22, _, _, h =>
    exact ⟨_, _, _, rfl, rfl, h.stay (by decide) (by decide)⟩
  | 2, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.dx, rfl, h.stay (by decide) (by decide)⟩
  | 4, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.px, rfl, h.stay (by decide) (by decide)⟩
  | 9, _, _, h =>
    exact ⟨_, _, _, laneExec_load rfl rfl rfl h.res, rfl, h.stay (by decide) (by decide)⟩
  | 17, _, _, h =>
    have hv : Value.bin .uLessThan (.scalar (.u32 (lane32 t))) (.scalar (.u32 32)) =
        .ok (.scalar (.bool false)) := by rw [← hcm]; rfl
    exact ⟨_, _, _, laneExec_bin rfl rfl rfl hv, rfl, h.stay (by decide) (by decide)⟩
  | 21, _, _, h => exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (h.fst rfl), rfl, rfl⟩
  | 11, _, hc, _ | 13, _, hc, _ | 14, _, hc, _ => exact absurd (by decide) hc
  | j + 23, hlt, _, _ => omega

/-- One non-collective step of a lane. -/
theorem lane_ok {k : Fin 32 → Nat} {t : Fin 32} (rv : Oracle)
    (hlt : k t < len (anyDep I) (commits I t)) (hc : k t ∉ colls (anyDep I)) :
    ∃ th m' ev, laneExec prog .sc rv (tr I t (k t)) (mem I (balAt I k) (firstAt I k)) =
        .ok (th, m', ev) ∧ bumpPo th ev = tr I t (k t + 1) ∧
      m' = mem I (balAt I (bump k t)) (firstAt I (bump k t)) := by
  have hle := istar_le I
  have hcm := commits_eq I t
  have hsm : StepMem I (anyDep I) (commits I t) (BitVec.ofNat 32 (istar I)) t (k t)
      (mem I (balAt I k) (firstAt I k)) (mem I (balAt I (bump k t)) (firstAt I (bump k t))) := by
    refine ⟨read_dx I t, read_px I t, read_reserve I, fun h1 h2 => ?_, fun h => ?_, fun h1 h2 => ?_⟩
    · have hne : k t ≠ kFirst (anyDep I) (commits I t) := by
        rw [h2, h1]; cases anyDep I <;> decide
      rw [firstAt_bump I hne]
      exact write_bal I t _ (balAt_store I h1 h2)
    · have hne : commits I t = true → k t ≠ kBal (anyDep I) := by
        intro h1; rw [h, h1]; cases anyDep I <;> decide
      rw [balAt_bump I hne]
      exact write_first I t _ (firstAt_store I h)
    · rw [balAt_bump I h1, firstAt_bump I h2]
  have his : anyDep I = false → BitVec.ofNat 32 (istar I) = 32 := fun h => by
    have h' : ¬ istar I < 32 := by simpa [anyDep] using h
    rw [show istar I = 32 by omega]; rfl
  unfold tr
  generalize BitVec.ofNat 32 (istar I) = is at *
  generalize hj : k t = j at *
  cases ha : anyDep I <;> cases hb : commits I t <;> rw [ha] at hsm hlt hc his <;>
    rw [hb] at hsm hlt hcm
  · obtain rfl := his rfl; exact step_nn I t j rv hcm hsm hlt hc
  · obtain rfl := his rfl; exact step_nc I t j rv hcm hsm hlt hc
  · exact step_an I is t j rv hcm hsm hlt hc
  · exact step_ac I is t j rv hcm hsm hlt hc

/-- One collective step of all lanes. -/
theorem group_ok {c : Nat} (hc : c ∈ colls (anyDep I)) {t : Fin 32} {b : Block Instr} {i : Instr}
    (hs : siteAt prog (tr I t c).dyn.label (tr I t c).pc = some (.instr b i)) {core : Core 32}
    (hth : core.threads = fun u => tr I u c) :
    (groupStep {} i (fun _ => true) core).1 =
      { core with threads := fun u => tr I u (c + 1) } := by
  -- `row` and `regs` up to a collective do not depend on `commits`
  have fin : ∀ {r : Id} {op : GroupInstr} {args : List Id} {vs : Fin 32 → List Value}
      {out : Fin 32 → Value}, (∀ u, (tr I u c).getAll args = .ok (vs u)) →
      (∀ u, groupEval op (fun _ => true) vs u = .ok (out u)) →
      (∀ u, (tr I u c).def_ r (out u) = tr I u (c + 1)) →
      (groupStep {} (.group r op args) (fun _ => true) core).1 =
        { core with threads := fun u => tr I u (c + 1) } := by
    intro r op args vs out h1 h2 h3
    rw [groupStep_ok (vs := vs) (out := out) (fun u => by rw [hth]; exact h1 u) h2]
    simp only [hth, h3]
  have hany := any_iff I
  have hlsb := eval_lsb I
  revert fin hs
  unfold tr
  generalize BitVec.ofNat 32 (istar I) = is at *
  generalize commits I = cm
  have ha' : anyDep I = decide (istar I < 32) := rfl
  rw [← ha'] at hany
  have halt : anyDep I = true → istar I < 32 := fun h => by simpa [anyDep] using h
  generalize anyDep I = a at *
  intro hs fin
  have cases_c : c = 11 ∨ c = 13 ∨ c = 14 ∨ (a = true ∧ c = 17) := by
    cases a <;> simp [colls] at hc ⊢ <;> exact hc
  rcases cases_c with rfl | rfl | rfl | ⟨rfl, rfl⟩
  · have : i = .group 30 (.arith .iAdd .inclusiveScan) [26] := by
      cases a <;> cases hx : cm t <;> rw [hx] at hs <;> cases hs <;> rfl
    subst this
    refine fin (fun u => ?_) (eval_scan I) (fun u => ?_)
    · cases a <;> cases cm u <;> rfl
    · cases a <;> cases cm u <;> rfl
  · have : i = .group 32 .ballot [31] := by
      cases a <;> cases hx : cm t <;> rw [hx] at hs <;> cases hs <;> rfl
    subst this
    refine fin (fun u => ?_) (eval_ballot I) (fun u => ?_)
    · cases a <;> cases cm u <;> rfl
    · cases a <;> cases cm u <;> rfl
  · have : i = .group 33 .any [31] := by
      cases a <;> cases hx : cm t <;> rw [hx] at hs <;> cases hs <;> rfl
    subst this
    refine fin (out := fun _ => .scalar (.bool a)) (fun u => ?_)
      (fun u => by rw [eval_any I u, hany]) (fun u => ?_)
    · cases a <;> cases cm u <;> rfl
    · cases a <;> cases cm u <;> rfl
  · have : i = .group 34 .ballotFindLSB [32] := by
      cases hx : cm t <;> rw [hx] at hs <;> cases hs <;> rfl
    subst this
    refine fin (fun u => ?_) (hlsb (halt rfl)) (fun u => ?_)
    · cases cm u <;> rfl
    · cases cm u <;> rfl

/-! Facts about the control skeleton, for all branch outcomes. -/

theorem row_running : ∀ a c, ∀ k, k ≤ len a c → (row a c k).running = decide (k < len a c) := by
  decide +kernel
theorem colls_lt : ∀ a c, ∀ k ∈ colls a, k < len a c := by decide +kernel
theorem row_cls : ∀ a c, ∀ k, k < len a c →
    (classAt prog (row a c k).dyn.label (row a c k).pc = .subgroup ↔ k ∈ colls a) := by
  decide +kernel
theorem row_same : ∀ a c c', ∀ k ∈ colls a,
    (row a c k).dyn = (row a c' k).dyn ∧ (row a c k).pc = (row a c' k).pc := by decide +kernel
theorem row_before : ∀ a c c', ∀ k ∈ colls a, ∀ j, j < k →
    (if (row a c' j).dyn = (row a c k).dyn then (row a c' j).pc != (row a c k).pc
      else mayReach (row a c' j).dyn (row a c' j).pc (row a c' j).stack (row a c k).dyn) = true := by
  decide +kernel
theorem stores_last : ∀ a c, kFirst a c < len a c ∧ (c = true → kBal a < len a c) := by decide

def outline : Outline {} prog (start I) where
  len t := len (anyDep I) (commits I t)
  tr := tr I
  colls := colls (anyDep I)
  MemInv k m := m = mem I (balAt I k) (firstAt I k)
  threads₀ := by
    funext t
    unfold tr
    cases anyDep I <;> cases commits I t <;> rfl
  mem₀ := by
    have h1 : balAt I (fun _ => 0) = I.balance₀ := by funext i; simp [balAt]
    have h2 : firstAt I (fun _ => 0) = I.first₀ := by funext i; simp [firstAt]
    rw [h1, h2]; rfl
  ub₀ := rfl
  running := fun t k hk => row_running (anyDep I) (commits I t) k hk
  coll_lt := fun c hc t => colls_lt _ _ c hc
  cls := fun t k hk => row_cls _ _ k hk
  lane := by
    intro k m t rv _ _ hm hlt hc
    subst hm
    exact lane_ok I rv hlt hc
  group := by
    intro c hc t b i hs core hth hub
    rw [group_ok I hc hs hth]
    exact ⟨rfl, hub, rfl⟩
  mem_group := by
    intro c hc m hm
    have h1 : balAt I (fun _ => c + 1) = balAt I fun _ => c := by
      funext i
      have : c ≠ kBal (anyDep I) := by
        revert hc; cases anyDep I <;> simp [colls, kBal] <;> omega
      simp only [balAt, show kBal (anyDep I) < c + 1 ↔ kBal (anyDep I) < c by omega]
    have h2 : firstAt I (fun _ => c + 1) = firstAt I fun _ => c := by
      funext i
      have : c ≠ kFirst (anyDep I) (commits I i) := by
        revert hc
        cases anyDep I <;> cases commits I i <;> simp [colls, kFirst, len] <;> omega
      simp only [firstAt, show kFirst (anyDep I) (commits I i) < c + 1 ↔
        kFirst (anyDep I) (commits I i) < c by omega]
    rw [hm, h1, h2]
  same := fun c hc t u => row_same _ _ _ c hc
  before := fun c hc t u j hj => row_before _ _ _ c hc j hj

/-! ## The theorems -/

/-- No execution of the kernel, under any policy and on any input, has undefined behaviour. -/
theorem binPrefix_safe (p : SimtStepPolicy) : Safe p {} prog (start I) := (outline I).safe p

/-- Every completed execution, under any policy and on any input, commits exactly the bins before
`istar` with their prefix balances, reports `istar` from every lane, and changes nothing else. -/
theorem binPrefix_final {p : SimtStepPolicy} {tr : List Emit} {s : State 32}
    (he : Exec p {} prog (start I) tr s) (hd : s.core.done) :
    s.core.mem = mem I (balances I) fun _ => some (BitVec.ofNat 64 (istar I)) := by
  have h : s.core.mem = mem I (balAt I fun t => len (anyDep I) (commits I t))
      (firstAt I fun t => len (anyDep I) (commits I t)) :=
    ((outline I).final he hd).1
  have hle := istar_le I
  have h1 : balAt I (fun t => len (anyDep I) (commits I t)) = balances I := by
    funext i
    simp only [balAt, balances]
    by_cases hi : i.val < istar I
    · have hc : commits I i = true := by simpa [commits] using hi
      rw [ite_eq_left ⟨hc, (stores_last _ _).2 hc⟩, ite_eq_left hi]
      congr 1
      have hp := (istar_first I).1 i hi
      have hr := I.reserve.toNat_lt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, cum_toNat, res64_toNat]
      omega
    · have hc : commits I i = false := by simpa [commits] using hi
      simp [hc, hi]
  have h2 : firstAt I (fun t => len (anyDep I) (commits I t)) =
      fun _ => some (BitVec.ofNat 64 (istar I)) := by
    funext i
    simp only [firstAt]
    rw [ite_eq_left (stores_last _ _).1]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h, h1, h2]

/-- `SSO` executions neither deadlock nor run forever; in particular completed ones exist. -/
theorem binPrefix_total :
    (∀ tr s, Exec SSO {} prog (start I) tr s →
      s.core.done ∨ ∃ c s' ev, step SSO {} prog s c = some (s', ev)) ∧
    Acc (fun s' s => ∃ c ev, step SSO {} prog s c = some (s', ev)) (start I) ∧
    ∃ tr s, Exec SSO {} prog (start I) tr s ∧ s.core.done :=
  ⟨fun _ _ he => (outline I).progress he, (outline I).terminates, (outline I).exists_done⟩

/-! ## Agreement with the sequential loop -/

/-- The loop's results in terms of prefix sums. -/
theorem seqRun_spec : ∀ (ds : List Nat) (bal : Nat),
    (∀ i, i < (seqRun bal ds).length → (ds.take (i + 1)).sum ≤ bal ∧
      (seqRun bal ds)[i]? = some (bal - (ds.take (i + 1)).sum)) ∧
    (seqRun bal ds).length ≤ ds.length ∧
    ((seqRun bal ds).length < ds.length → bal < (ds.take ((seqRun bal ds).length + 1)).sum)
  | [], bal => by simp [seqRun]
  | d :: ds, bal => by
    unfold seqRun
    split
    · rename_i hd
      obtain ⟨h1, h2, h3⟩ := seqRun_spec ds (bal - d)
      refine ⟨fun i hi => ?_, by simpa using h2, fun h => ?_⟩
      · cases i with
        | zero => simp [hd]
        | succ i =>
          have := h1 i (by simpa using hi)
          simp only [List.take_succ_cons, List.sum_cons, List.getElem?_cons_succ, this.2]
          exact ⟨by omega, by congr 1; omega⟩
      · have := h3 (by simpa using h)
        simp only [List.length_cons, List.take_succ_cons, List.sum_cons]; omega
    · rename_i hd
      refine ⟨fun i hi => by simp at hi, by simp, fun _ => ?_⟩
      simp; omega

/-- The bins' demands in order. -/
def demands : List Nat := (List.finRange 32).map (dy I)

theorem prefixSum_eq_take (i : Fin 32) : prefixSum I i = ((demands I).take (i.val + 1)).sum := by
  have h : ∀ i : Fin 32, (List.finRange 32).filter (fun j => decide (j ≤ i)) =
      (List.finRange 32).take (i.val + 1) := by decide +kernel
  rw [prefixSum, h, demands, List.map_take]

/-- `istar` is the number of bins the sequential loop commits. -/
theorem istar_eq_seqRun : istar I = (seqRun I.reserve.toNat (demands I)).length := by
  obtain ⟨h1, h2, h3⟩ := seqRun_spec (demands I) I.reserve.toNat
  obtain ⟨g1, g2⟩ := istar_first I
  have hle := istar_le I
  have hl : (demands I).length = 32 := by simp [demands]
  rw [hl] at h2 h3
  rcases Nat.lt_trichotomy (istar I) (seqRun I.reserve.toNat (demands I)).length with h | h | h
  · have a1 := g2 ⟨istar I, by omega⟩ rfl
    have a2 := (h1 _ h).1
    rw [prefixSum_eq_take] at a1
    simp only at a1
    omega
  · exact h
  · have a1 := h3 (by omega)
    have a2 := g1 ⟨_, Nat.lt_of_lt_of_le h hle⟩ h
    rw [prefixSum_eq_take] at a2
    simp only at a2
    omega

/-- The balance written by a committing lane is the loop's running balance after that bin. -/
theorem balance_eq_seqRun (i : Fin 32) (h : i.val < istar I) :
    (seqRun I.reserve.toNat (demands I))[i.val]? = some (I.reserve.toNat - prefixSum I i) := by
  rw [prefixSum_eq_take]
  exact ((seqRun_spec _ _).1 i.val (istar_eq_seqRun I ▸ h)).2

end

/-! ## Why the scan is 64 bits wide -/

/-- Bins 0 and 1 demand `2^31` each, the others nothing; the reserve covers one of them. -/
def wrapping : Input where
  dx i := if i.val < 2 then 0xFFFFFFFF else 0
  px _ := 0x80000001
  reserve := 0x80000000
  balance₀ _ := none
  first₀ _ := none

/-- Bin 1 depletes the reserve, but a 32-bit scan of the same demands wraps to 0 there and never
exceeds the reserve in any lane. -/
theorem u32_scan_misses_depletion :
    istar wrapping = 1 ∧ ∀ t : Fin 32, ∃ v : BitVec 32,
      groupEval (.arith .iAdd .inclusiveScan) (fun _ => true)
        (fun j => [.scalar (.u32 (BitVec.ofNat 32 (dy wrapping j)))]) t = .ok (.scalar (.u32 v)) ∧
      v.toNat ≤ wrapping.reserve.toNat := by
  refine ⟨by decide +kernel, fun t => ?_⟩
  have h : ∀ t : Fin 32, groupEval (.arith .iAdd .inclusiveScan) (fun _ => true)
      (fun j => [.scalar (.u32 (BitVec.ofNat 32 (dy wrapping j)))]) t =
      .ok (.scalar (.u32 (if t = 0 then 0x80000000 else 0))) := by decide +kernel
  refine ⟨_, h t, ?_⟩
  split <;> decide

#leanspv_verify_axioms prog_valid
#leanspv_verify_axioms binPrefix_safe
#leanspv_verify_axioms binPrefix_final
#leanspv_verify_axioms binPrefix_total
#leanspv_verify_axioms istar_first
#leanspv_verify_axioms istar_eq_seqRun
#leanspv_verify_axioms balance_eq_seqRun
#leanspv_verify_axioms u32_scan_misses_depletion

end LeanSpv.Examples.Wave32BinPrefix
