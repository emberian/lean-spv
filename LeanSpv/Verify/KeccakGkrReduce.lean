import LeanSpv.Verify.WordMap
import LeanSpv.Verify.KeccakGkrReduceBinary

/-!
# A shipped shader XORs the partial sums of a sumcheck round (`LeanSpv.Verify.KeccakGkrReduce`)

`keccak_gkr_reduce.comp` of dsig-vulkan, as its build compiles it. The kernel before it leaves one row of `n` words for each
range of instances; this one XORs the rows, which adds up the coefficients of a round polynomial over GF(2^192) or GF(2^320).
The theorems hold for every `n` and every number of rows whose words the host has provided.
-/

namespace LeanSpv.Verify.KeccakGkrReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-- XOR of the first `r` rows of `n` words at column `i`. -/
def rows (x : List (BitVec 32)) (n i : Nat) : Nat → BitVec 32
  | 0 => 0
  | r + 1 => rows x n i r ^^^ x[r * n + i]?.getD 0

/-- What invocation `i` stores. -/
def out (x : List (BitVec 32)) (n ranges i : Nat) : Option (BitVec 32) := if i < n then some (rows x n i ranges) else none

/-- What the host has to provide: `ranges` rows of `n` words in the input, room for one row in the output, indices and
invocation numbers that fit into 32 bits, and the push constants `n` and `ranges`, possibly with more behind them. -/
structure Ready (numWg : Nat) (n ranges : BitVec 32) (p x : List (BitVec 32)) (y : List (Option (BitVec 32))) : Prop where
  push    : ∃ q, p = n :: ranges :: q
  input   : ranges.toNat * n.toNat ≤ x.length
  output  : n.toNat ≤ y.length
  index   : ranges.toNat * n.toNat < 2 ^ 32
  numbers : numWg * 64 ≤ 2 ^ 32

/-! ## The run of an invocation -/

section
variable {n ranges : BitVec 32} {q x : List (BitVec 32)} {y : List (Option (BitVec 32))} {G : Prop}

/-- The registers that are read in more than one block. -/
def base : List (Id × Value) :=
  let v (i : Nat) : Value := .scalar (.ptr (varPtr .function i 0))
  (76, v 1) :: (77, v 2) :: (78, v 3) :: entry.consts

/-- The variables: the built-in, `i`, `x` and `r`. -/
def vars (g : List (Option (BitVec 32))) (i s r : BitVec 32) : List Var :=
  [(.private_, g), (.function, [some i]), (.function, [some s]), (.function, [some r])]

/-- An invocation at the start of a block. -/
def at_ (d : Dyn) (prev : Id) (st : List Simt.Frame) (vs : List Var) (po : Nat) : Thread :=
  { dyn := d, prev, stack := st, regs := base, priv := varMem 0 vs, po }

theorem wp_loop {i : BitVec 32} (hi : i.toNat < n.toNat) (hin : ranges.toNat * n.toNat ≤ x.length) (hout : n.toNat ≤ y.length)
    (hidx : ranges.toNat * n.toNat < 2 ^ 32) : ∀ (m : Nat) (r : BitVec 32), r.toNat + m = ranges.toNat → ∀ (G : Prop) g s d prev st po,
      d.label = 87 → (G → s = rows x n.toNat i.toNat r.toNat) →
      Wp prog (mapMem (n :: ranges :: q) x y) noResults (26 * m + 14) (Does x (outAt i.toNat) (out x n.toNat ranges.toNat i.toNat) G)
        (at_ d prev st (vars g i s r) po)
  | 0, r, hr, G, g, s, d, prev, st, po, hd, hs => by
    have hb : prog.block? d.label = some prog.blocks[4] := by rw [hd]; rfl
    wp_label
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have hb : prog.block? d.label = some prog.blocks[5] := by rw [hd]; rfl
    wp_label
    wp_get
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push rfl hb rfl rfl 1 rfl rfl ?_
    wp_bin (.bool (decide (r < ranges)))
    refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
    rw [decide_eq_false (by rw [BitVec.lt_def]; omega)] at hd
    have hb : prog.block? d.label = some prog.blocks[8] := by rw [hd]; rfl
    wp_label
    wp_get
    wp_get
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_out rfl hb rfl rfl i.toNat rfl rfl (by omega) ?_
    refine .term rfl hb rfl rfl (.halt rfl (.push (.store fun hG => ?_)))
    rw [out, ite_eq_left hi, hs hG, show r.toNat = ranges.toNat by omega]
  | m + 1, r, hr, G, g, s, d, prev, st, po, hd, hs => by
    have hr1 : (r + 1#32).toNat = r.toNat + 1 := by
      have := ranges.isLt
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hle : (r.toNat + 1) * n.toNat ≤ ranges.toNat * n.toNat := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hle
    have hj : (r * n + i).toNat = r.toNat * n.toNat + i.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (a := r.toNat * n.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
    have ih := wp_loop hi hin hout hidx m (r + 1#32) (by omega)
    rw [show 26 * (m + 1) + 14 = 26 * m + 14 + 26 by omega]
    have hb : prog.block? d.label = some prog.blocks[4] := by rw [hd]; rfl
    wp_label
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have hb : prog.block? d.label = some prog.blocks[5] := by rw [hd]; rfl
    wp_label
    wp_get
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push rfl hb rfl rfl 1 rfl rfl ?_
    wp_bin (.bool (decide (r < ranges)))
    refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
    rw [decide_eq_true (by rw [BitVec.lt_def]; omega)] at hd
    have hb : prog.block? d.label = some prog.blocks[6] := by rw [hd]; rfl
    wp_label
    wp_get
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push rfl hb rfl rfl 0 rfl rfl ?_
    wp_bin (.u32 (r * n))
    wp_get
    wp_bin (.u32 (r * n + i))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine .mono (P := Does x (outAt i.toNat) (out x n.toNat ranges.toNat i.toNat) G) ?_ fun es he => .push (.push he)
    refine wp_in rfl hb rfl rfl (r * n + i).toNat rfl (by omega) fun v => ?_
    wp_get
    wp_bin (.u32 (s ^^^ v))
    wp_set
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have hb : prog.block? d.label = some prog.blocks[7] := by rw [hd]; rfl
    wp_label
    wp_get
    wp_bin (.u32 (r + 1#32))
    wp_set
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    refine .forget (r := base) (regs_ext (by kernel_rfl)) (ih _ g (s ^^^ v) d _ st _ hd fun hG => ?_)
    rw [hr1, rows, hG.2, hs hG.1, ← hj, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- **The run of invocation `i`**, whatever it loads. -/
theorem lane_wp {i : Nat} (hi32 : i < 2 ^ 32) (hin : ranges.toNat * n.toNat ≤ x.length) (hout : n.toNat ≤ y.length)
    (hidx : ranges.toNat * n.toNat < 2 ^ 32) (β : BuiltInVar → Nat → Nat) (hβ : β .globalInvocationId 0 = i) :
    Wp prog (mapMem (n :: ranges :: q) x y) noResults (if i < n.toNat then 26 * ranges.toNat + 38 else 22)
      (Does x (outAt i) (out x n.toNat ranges.toNat i) True) (entry.lane β) := by
  have h1 : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt hi32
  generalize hK : (if i < n.toNat then 26 * ranges.toNat + 38 else 22) = K
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 20 := by
    split at hK
    · exact ⟨26 * ranges.toNat + 18, by omega⟩
    · exact ⟨2, by omega⟩
  show Wp _ _ _ _ _ { entry.lane β with priv := varMem 0 [] }
  have hb : prog.block? (entry.lane β).dyn.label = some prog.blocks[0] := rfl
  wp_label
  wp_new
  wp_set
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 1
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 2
  refine wp_goto rfl hb rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[1] := by rw [hd]; rfl
  wp_label
  wp_new
  wp_new
  wp_new
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_get
  wp_set
  wp_get
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push rfl hb rfl rfl 0 rfl rfl ?_
  refine .mono (P := Does x (outAt i) (out x n.toNat ranges.toNat i) True) ?_ fun es he => .push he
  wp_bin (.bool (decide (n ≤ BitVec.ofNat 32 (β .globalInvocationId 0))))
  refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
  by_cases hi : i < n.toNat
  · rw [decide_eq_false (by rw [BitVec.le_def, hβ, h1]; omega)] at hd
    rw [ite_eq_left hi] at hK
    obtain rfl : L = 26 * ranges.toNat + 14 + 4 := by omega
    have hb : prog.block? d.label = some prog.blocks[3] := by rw [hd]; rfl
    wp_label
    wp_set
    wp_set
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have h := wp_loop (q := q) (x := x) (y := y) (i := BitVec.ofNat 32 (β .globalInvocationId 0)) (by rw [hβ, h1]; exact hi) hin hout hidx
      ranges.toNat 0 (Nat.zero_add _) True
      [some (BitVec.ofNat 32 (β .globalInvocationId 0)), some (BitVec.ofNat 32 (β .globalInvocationId 1)), some (BitVec.ofNat 32 (β .globalInvocationId 2))] 0 d 86 st 1 hd fun _ => rfl
    rw [show (BitVec.ofNat 32 (β .globalInvocationId 0)).toNat = i by rw [hβ, h1]] at h
    exact .forget (r := base) (regs_ext (by kernel_rfl)) h
  · rw [decide_eq_true (by rw [BitVec.le_def, hβ, h1]; omega)] at hd
    rw [ite_eq_right hi] at hK
    obtain rfl : L = 2 := by omega
    have hb : prog.block? d.label = some prog.blocks[2] := by rw [hd]; rfl
    wp_label
    exact .term rfl hb rfl rfl (.halt rfl (.stop fun _ => by rw [out, ite_eq_right hi]))

end

theorem wordMap {numWg : Nat} {n ranges : BitVec 32} {p x : List (BitVec 32)} {y : List (Option (BitVec 32))} (h : Ready numWg n ranges p x y) :
    WordMap entry numWg p x y (out x n.toNat ranges.toNat) where
  row := ⟨64, rfl⟩
  numbers := h.numbers
  steady := by decide +kernel
  barriers := by decide +kernel
  alone := by decide +kernel
  room i v _ hv := by
    unfold out at hv
    split at hv
    · have := h.output; omega
    · cases hv
  lane i hi := by
    obtain ⟨q, rfl⟩ := h.push
    exact ⟨_, lane_wp (Nat.lt_of_lt_of_le hi h.numbers) h.input h.output h.index⟩

#leanspv_verify_axioms wordMap

end LeanSpv.Verify.KeccakGkrReduce
