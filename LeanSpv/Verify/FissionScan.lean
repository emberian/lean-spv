import LeanSpv.Verify.Inhabited
import LeanSpv.Verify.FissionScanLanes

/-!
# A saturating accumulator scanned across subgroups (`LeanSpv.Verify.FissionScan`)

`tests/shaders/fission_scan.comp`, compiled by `glslc -O`. Transaction `i` of 128 needs the value a pool's fee
accumulator has after the `i` transactions before it, where each adds its fee and the accumulator stops at a cap. Four
Wave32 subgroups compute all 128 values at once: an exclusive scan in each, the totals handed over in shared memory, and
after `barrier()` a sum of the totals of the earlier subgroups.

* `binary`: the words of the `.spv` file decode, validate and lift to `entry`;
* `sound`: no undefined behaviour and no data race, in any execution, under any subgroup model;
* `correct`: the host reads `min (start + fees before i) cap`, in 32-bit arithmetic;
* `correct_sequential`: if the sum of start value and fees fits 32 bits, that is what processing the transactions one
  after another gives.
-/

namespace LeanSpv.Verify.FissionScan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-- A collective on a path is the scan or the sum of the totals. -/
theorem lane_collective {i : Fin 128} {p : Dyn × Nat} {j : Nat} {b : Block Instr} {r : Id} {op : GroupInstr}
    {args : List Id} (h : (p, j) ∈ rows i) (hs : siteAt prog p.1.label p.2 = some (.instr b (.group r op args))) :
    (p = scanPt ∧ op = .arith .iAdd .exclusiveScan 0 ∧ args = [96] ∧ j = 14) ∨
    (p = carryPt ∧ op = .arith .iAdd .reduce 0 ∧ args = [109] ∧ j = carryStep i) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · cases hs; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · cases hs
  · cases hs; exact .inr ⟨rfl, rfl, rfl, rfl⟩

theorem all_scan (i : Fin 128) : visits (rows i) scanPt = true := visits_iff.2 ⟨14, List.mem_cons_self ..⟩
theorem all_carry (i : Fin 128) : visits (rows i) carryPt = true :=
  visits_iff.2 ⟨carryStep i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

/-! ## The dispatch is certified -/

variable {s c : UInt32} {x : Fin 128 → UInt32}

/-- Index of an invocation. -/
def idx (a : Inv (dispatch s c x)) : Fin 128 :=
  ⟨a.g.val * 32 + a.t.val, by have h1 : a.g.val < 4 := a.g.isLt; have h2 : a.t.val < 32 := a.t.isLt; omega⟩

def inv (g : Fin 4) (t : Fin 32) : Inv (dispatch s c x) := ⟨(0 : Fin 1), g, t⟩

theorem inv_eq (a : Inv (dispatch s c x)) : a = inv a.g a.t := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- Invocation `t` of subgroup `g`. -/
def at_ (g : Fin 4) (t : Fin 32) : Fin 128 := ⟨g.val * 32 + t.val, by omega⟩

theorem idx_inv (g : Fin 4) (t : Fin 32) : idx (inv g t : Inv (dispatch s c x)) = at_ g t := rfl

theorem at_div (g : Fin 4) (t : Fin 32) : (at_ g t).val / 32 = g.val ∧ (at_ g t).val % 32 = t.val := by
  simp only [at_]; omega

theorem start_eq (g : Fin 4) (t : Fin 32) : ((dispatch s c x).start 0 g.val).core.threads t = lane₀ (at_ g t) := by
  simp only [lane₀, at_div]; rfl

theorem start_lane (a : Inv (dispatch s c x)) : ((dispatch s c x).start a.w a.g).core.threads a.t = lane₀ (idx a) := by
  rw [inv_eq a]; exact start_eq a.g a.t

/-- Who may write a word: the last lane of subgroup `g` its total before the barrier, and invocation `i` result `i`. -/
def ownership (s c : UInt32) (x : Fin 128 → UInt32) : Ownership (dispatch s c x) where
  grain _ _ := 4
  owner l z :=
    let n := l.byteAddr / 4
    if l.storageClass = .workgroup then if z = (0, 0) then some (inv ⟨n % 4, by omega⟩ 31) else none
    else if l.binding = 1 then some (inv ⟨n / 32 % 4, by omega⟩ ⟨n % 32, by omega⟩) else none

theorem allowed (g : Fin 4) (t : Fin 32) (o : Nat → Oracle) :
    (ownership s c x).allowsAll (inv g t) (evs (at_ g t) o) = true := by
  have h : ∀ g : Fin 4, (List.finRange 32).map (fun t => (ownership s c x).allowsAll (inv g t) (evs (at_ g t) o)) =
      (List.finRange 32).map fun _ => true := by
    intro g
    match g with
    | 0 | 1 | 2 | 3 => kernel_rfl
  exact of_table (h g) t

def part (s c : UInt32) (x : Fin 128 → UInt32) (_ : Fin (dispatch s c x).numWg) (g : Fin (dispatch s c x).sgPerWg)
    (p : Dyn × Nat) (t : Fin (dispatch s c x).sgSize) : Bool := visits (rows (at_ g t)) p

theorem rows_ok (g : Fin 4) : rowsOk ((dispatch s c x).env 0 g) prog (fun t : Fin 32 => rows (at_ g t)) = true := by
  match g with
  | 0 | 1 | 2 | 3 => kernel_rfl

theorem lanes_all : lanes (fun _ : Fin 32 => true) = List.finRange 32 := List.filter_eq_self.mpr fun _ _ => rfl

/-- The scan in a subgroup whose lanes run with the oracles `o`. -/
theorem scan_result {o : Fin 32 → Nat → Oracle} {ths : Fin 32 → Thread} {g : Fin 4}
    (h : ∀ t : Fin 32, Passes prog mem₀ dec (o t) (lane₀ (at_ g t)) scanPt 14 (ths t)) (t : Fin 32) :
    groupEval (.arith .iAdd .exclusiveScan 0) (fun _ => true) (fun u => operands [96] (ths u)) t = .ok (.scalar (.u32
      (((List.finRange 32).filter fun u => decide (u < t)).map fun u => loaded (o u 13)).sum)) := by
  rw [exclusiveScan_iAdd (v := fun u => loaded (o u 13)) t rfl, lanes_all]
  intro u _
  obtain ⟨⟨es, hu⟩, -⟩ := h u
  have := scan_operand (at_ g u) (o u)
  rw [hu] at this
  exact Option.some.inj this

/-- The sum of the totals. -/
theorem carry_result {o : Fin 32 → Nat → Oracle} {ths : Fin 32 → Thread} {g : Fin 4}
    (h : ∀ t : Fin 32, Passes prog mem₀ dec (o t) (lane₀ (at_ g t)) carryPt (carryStep (at_ g t)) (ths t)) (t : Fin 32) :
    groupEval (.arith .iAdd .reduce 0) (fun _ => true) (fun u => operands [109] (ths u)) t =
      .ok (.scalar (.u32 ((List.finRange 32).map fun u => share (at_ g u) (o u)).sum)) := by
  rw [reduce_iAdd (v := fun u => share (at_ g u) (o u)) t rfl, lanes_all]
  intro u _
  obtain ⟨⟨es, hu⟩, -⟩ := h u
  have := carry_operand (at_ g u) (o u)
  rw [hu] at this
  exact Option.some.inj this

theorem part_scan (g : Fin 4) : (fun t : Fin 32 => visits (rows (at_ g t)) scanPt) = fun _ => true := by
  funext t; exact all_scan _
theorem part_carry (g : Fin 4) : (fun t : Fin 32 => visits (rows (at_ g t)) carryPt) = fun _ => true := by
  funext t; exact all_carry _

/-- In each subgroup all lanes come to the scan, to the barrier and to the sum. -/
theorem lanes_meet (s c : UInt32) (x : Fin 128 → UInt32) (g : Fin 4) : Meets (n := 32) ((dispatch s c x).env 0 g.val) prog mem₀
    (fun _ => dec) ((dispatch s c x).start 0 g.val).core.threads (fun p t => visits (rows (at_ g t)) p) := by
  refine Meets.of_rows (K := fun t => steps (at_ g t)) (fun t o => ?_) (rows_ok g) ?_
  · rw [start_eq]; exact ⟨_, lane_run _ o⟩
  · intro p b r op args hsite o j ths hp t ht
    have hc : ∀ t : Fin 32, visits (rows (at_ g t)) p = true → _ := fun t ht => lane_collective (hp t ht).1 hsite
    rcases hc t ht with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
    · have hred := scan_result (g := g) (o := o) (ths := ths) (fun u => by
        have h1 : Passes prog mem₀ dec (o u) (((dispatch s c x).start 0 g.val).core.threads u) scanPt (j u) (ths u) :=
          (hp u (all_scan _)).2
        have h2 : j u = 14 := by
          rcases hc u (all_scan _) with h | h
          · exact h.2.2.2
          · cases h.1
        rw [h2, start_eq] at h1
        exact h1) t
      refine ⟨(((List.finRange 32).filter fun u => decide (u < t)).map fun u => loaded (o u 13)).sum.toNat, ?_⟩
      rw [part_scan]
      refine hred.trans ?_
      simp only [dec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have hred := carry_result (g := g) (o := o) (ths := ths) (fun u => by
        have h1 : Passes prog mem₀ dec (o u) (((dispatch s c x).start 0 g.val).core.threads u) carryPt (j u) (ths u) :=
          (hp u (all_carry _)).2
        have h2 : j u = carryStep (at_ g u) := by
          rcases hc u (all_carry _) with h | h
          · cases h.1
          · exact h.2.2.2
        rw [h2, start_eq] at h1
        exact h1) t
      refine ⟨((List.finRange 32).map fun u => share (at_ g u) (o u)).sum.toNat, ?_⟩
      rw [part_carry]
      refine hred.trans ?_
      simp only [dec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem certified (s c : UInt32) (x : Fin 128 → UInt32) :
    Certified (dispatch s c x) mem₀ (fun _ => dec) (part s c x) (ownership s c x) where
  extent := extent s c x
  barriers := by show fullBarriers prog = true; decide
  meets w g := by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact lanes_meet s c x g
  owned a o K r hr hf := by
    rw [start_lane] at hr
    rw [rows_run (lane_run (idx a) o) hr hf]
    apply Ownership.ok_of_allowsAll
    rw [inv_eq a]
    exact allowed a.g a.t o

/-- **No undefined behaviour, no data race**, in any execution under any subgroup model. -/
theorem sound (s c : UInt32) (x : Fin 128 → UInt32) :
    (∀ pol (w : Fin 1) (g : Fin 4), Safe pol ((dispatch s c x).env w g) prog ((dispatch s c x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (dispatch s c x).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (dispatch s c x) R ex → VulkanRaceFree ex ∧ ¬ HasDataRace ex :=
  have h := kernel_sound binary rfl (certified s c x)
  ⟨h.2.1, fun he => ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-! ## Sums of fees -/

/-- Fee `n`, or 0. -/
def feeAt (x : Fin 128 → UInt32) (n : Nat) : BitVec 32 := if h : n < 128 then (x ⟨n, h⟩).toBitVec else 0

/-- The sum of the first `n` fees, modulo `2^32`. -/
def feesBefore (x : Fin 128 → UInt32) (n : Nat) : BitVec 32 := ((List.range n).map (feeAt x)).sum

theorem range_sum_add (f : Nat → BitVec 32) (a : Nat) : ∀ n,
    ((List.range (a + n)).map f).sum = ((List.range a).map f).sum + ((List.range n).map fun k => f (a + k)).sum
  | 0 => by simp
  | n + 1 => by
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_append, sum_append, sum_append,
      range_sum_add f a n]
    simp [BitVec.add_assoc]

theorem finRange_sum {n : Nat} (f : Nat → BitVec 32) (p : Nat → Bool) :
    (((List.finRange n).filter fun u => p u.val).map fun u => f u.val).sum = (((List.range n).filter p).map f).sum := by
  have : List.range n = (List.finRange n).map (·.val) := List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [this, List.filter_map, List.map_map]
  rfl

theorem range_filter (t : Nat) : ∀ n, t ≤ n → (List.range n).filter (fun u => decide (u < t)) = List.range t
  | 0, h => by obtain rfl : t = 0 := by omega
               rfl
  | n + 1, h => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge n t with hn | hn
    · obtain rfl : t = n + 1 := by omega
      rw [List.filter_eq_self.mpr (by simp; omega), List.range_succ]
      simp
    · rw [range_filter t n hn]; simp; omega

/-- A sum in which only the first `t` lanes take part. -/
theorem masked_sum (f : Nat → BitVec 32) {t n : Nat} (h : t ≤ n) :
    ((List.finRange n).map fun u => if u.val < t then f u.val else 0).sum = ((List.range t).map f).sum := by
  have key : ∀ l : List (Fin n), (l.map fun u => if u.val < t then f u.val else 0).sum =
      ((l.filter fun u => decide (u.val < t)).map fun u => f u.val).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a.val < t
      · rw [List.map_cons, List.sum_cons, ih, List.filter_cons_of_pos (by simpa using ha), ite_eq_left ha, List.map_cons,
          List.sum_cons]
      · rw [List.map_cons, List.sum_cons, ih, List.filter_cons_of_neg (by simpa using ha), ite_eq_right ha]
        exact BitVec.zero_add _
  rw [key, finRange_sum f fun u => decide (u < t), range_filter t n h]

theorem range_sum_succ (f : Nat → BitVec 32) (n : Nat) :
    ((List.range n).map f).sum + f n = ((List.range (n + 1)).map f).sum := by
  rw [range_sum_add f n 1]
  simp

/-- The totals of the first `g` subgroups. -/
theorem totals (x : Fin 128 → UInt32) : ∀ g, ((List.range g).map fun w =>
    ((List.range 32).map fun k => feeAt x (w * 32 + k)).sum).sum = feesBefore x (g * 32)
  | 0 => by rw [Nat.zero_mul]; simp only [feesBefore, List.range_zero, List.map_nil]
  | g + 1 => by
    rw [List.range_succ (n := g), List.map_append, sum_append, totals x g, feesBefore, feesBefore, Nat.succ_mul, range_sum_add,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    exact congrArg (_ + ·) (BitVec.add_zero _)

/-! ## The accumulator -/

/-- Position of the result among the events of a lane. -/
def outPos (i : Fin 128) : Nat := 4 + (if last i then 1 else 0) + if picks i then 1 else 0

theorem writes (i : Fin 128) (o : Nat → Oracle) : writesAt (evs i o) =
    (if last i then [(1, spineAt (i.val / 32))] else []) ++ [(outPos i, outAt i)] :=
  of_table (f := fun i => writesAt (evs i o)) (g := fun i => (if last i then [(1, spineAt (i.val / 32))] else []) ++
    [(outPos i, outAt i)]) (by kernel_rfl) i

/-- Every word is written once. -/
theorem writer {i : Fin 128} {o : Nat → Oracle} {p : Nat} {e : LaneEvent} {l : MemLoc} {w : Nat} {v : UInt64}
    (h : (evs i o)[p]? = some e) (hw : writeOf e.kind = some (l, w, v)) :
    (p = 1 ∧ i.val % 32 = 31 ∧ l = spineAt (i.val / 32)) ∨ (p = outPos i ∧ l = outAt i) := by
  have hm := mem_writesAt h hw
  rw [writes, List.mem_append] at hm
  rcases hm with hm | hm
  · split at hm
    · rename_i hl
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      exact .inl ⟨hm.1, by simpa [last] using hl, hm.2⟩
    · cases hm
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    exact .inr hm

theorem last_not_picks {i : Fin 128} (h : picks i = true) : last i = false := by
  simp only [picks, Nat.blt, Nat.ble_eq] at h
  simp only [last, beq_eq_false_iff_ne]
  have := i.isLt
  omega

/-- The reads of the accumulator and its cap, and the result. -/
theorem get_tail (i : Fin 128) (o : Nat → Oracle) :
    (evs i o)[outPos i - 2]? = some (readBuf (inAt 0) (loadedWord (o (carryStep i + 2)))) ∧
    (evs i o)[outPos i - 1]? = some (readBuf (inAt 1) (loadedWord (o (carryStep i + 6)))) ∧
    (evs i o)[outPos i]? = some (writeBuf (outAt i) (word (umin (loaded (o (carryStep i + 2)) +
      BitVec.ofNat 32 (o (carryStep i)) + BitVec.ofNat 32 (o 14)) (loaded (o (carryStep i + 6)))))) := by
  unfold evs outPos
  cases last i <;> cases picks i <;> exact ⟨rfl, rfl, rfl⟩

/-- The read of an earlier subgroup's total comes after the barrier. -/
theorem get_pick {i : Fin 128} (h : picks i = true) (o : Nat → Oracle) :
    (evs i o)[2]? = some (readLds (spineAt (i.val % 32)) (loadedWord (o (barrierStep i + 5)))) ∧ epochOf (evs i o) 2 = 1 := by
  unfold evs
  rw [h, last_not_picks h]
  exact ⟨rfl, rfl⟩

/-- The last lane's total comes before it. -/
theorem get_total {i : Fin 128} (h : last i = true) (o : Nat → Oracle) :
    (evs i o)[1]? = some (writeLds (spineAt (i.val / 32)) (word (total o))) ∧ epochOf (evs i o) 1 = 0 := by
  unfold evs
  rw [h]
  exact ⟨rfl, rfl⟩

theorem spineAt_inj {g g' : Nat} (h : spineAt g = spineAt g') : g = g' := by
  simp only [spineAt, MemLoc.mk.injEq, true_and] at h; omega
theorem outAt_inj {g g' : Nat} (h : outAt g = outAt g') : g = g' := by
  simp only [outAt, MemLoc.mk.injEq, true_and] at h; omega

/-- The host's words. -/
def inputs (s c : UInt32) (x : Fin 128 → UInt32) : List (BitVec 32) :=
  s.toBitVec :: c.toBitVec :: List.ofFn fun i => (x i).toBitVec

theorem input_cell {n : Nat} {v : BitVec 32} (h : (inputs s c x)[n]? = some v) :
    (inAt n, 4, some (word v)) ∈ (dispatch s c x).cells := by
  have h := mem_cells (D := dispatch s c x) (sc := .storageBuffer) (bi := 0) (i := n)
    (cs := (inputs s c x).map fun v => some (v.setWidth 64)) (c := some (v.setWidth 64))
    (List.mem_cons.mpr (.inl (congrArg (Buffer.ofWords _ _ _)
      (by simp only [inputs, List.map_cons, List.map_ofFn]; rfl)))) rfl (fun v hv => by
      simp only [List.mem_map, Option.some.injEq] at hv
      obtain ⟨_, -, rfl⟩ := hv
      exact ElemTy.trunc_u32 _) (by rw [List.getElem?_map, h]; rfl)
  rw [inAt, Nat.mul_comm]
  exact h

theorem output_cell (i : Fin 128) : ∃ v, (outAt i, 4, v) ∈ (dispatch s c x).cells := by
  have h := mem_cells (D := dispatch s c x) (sc := .storageBuffer) (bi := 1) (i := i.val)
    (cs := List.replicate 128 (some 0)) (c := some 0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl (fun v hv => by
      simp only [List.mem_replicate, Option.some.injEq] at hv
      rw [hv.2]; rfl) (by simp only [List.getElem?_replicate, i.isLt, ite_true])
  rw [outAt, Nat.mul_comm]
  exact ⟨_, h⟩

theorem hostGrain : (ownership s c x).HostGrain := fun _ _ _ => rfl

theorem extent_distinct (s c : UInt32) (x : Fin 128 → UInt32) : Distinct (dispatch s c x) := by
  show ([(StorageClass.storageBuffer, 0), (.workgroup, 42), (.storageBuffer, 1)] : List (StorageClass × Nat)).Nodup
  decide

theorem idx_at {a : Inv (dispatch s c x)} {g : Fin 4} {t : Fin 32} (h : (idx a).val = g.val * 32 + t.val) : a = inv g t := by
  have h1 : (idx a).val = a.g.val * 32 + a.t.val := rfl
  have h2 : a.t.val < 32 := a.t.isLt
  rw [inv_eq a, show a.g = g from Fin.ext (by omega), show a.t = t from Fin.ext (by omega)]

/-- **The word the host reads**, in every consistent execution under every subgroup model: start value and fees before
transaction `i`, added modulo `2^32`, and no more than the cap. -/
theorem correct {pol : SimtStepPolicy} {R : (dispatch s c x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch s c x) R ex) (i : Fin 128) :
    R.out (outAt i) = word (umin (s.toBitVec + feesBefore x i) c.toBitVec) := by
  have C := certified s c x
  have hb := C.barriers
  have ho := C.owned_runs he
  obtain ⟨o, h1, h2⟩ := C.runs he
  have ev : ∀ a, events R a = evs (idx a) (o a) := by
    intro a
    obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    rw [start_lane] at hr
    rw [← hev]; exact rows_run (lane_run (idx a) (o a)) hr hf
  -- the inputs
  have input : ∀ (a : Inv (dispatch s c x)) (p n k : Nat) (v : BitVec 32), (inputs s c x)[n]? = some v →
      (evs (idx a) (o a))[p]? = some (readBuf (inAt n) (loadedWord (o a k))) → loaded (o a k) = v := by
    intro a p n k v hv hp
    refine loaded_of (read_host he hb ho hostGrain (extent_distinct s c x) (a := a) (p := p) (l := inAt n) (w := 4)
      (e := readBuf (inAt n) (loadedWord (o a k))) (by rw [ev]; exact hp) rfl (input_cell hv) ?_)
    intro d r g w' u' hg hw
    rw [ev] at hg
    rcases writer hg hw with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [inAt, spineAt, outAt] at h
  have fee : ∀ (g : Fin 4) (t : Fin 32), loaded (o (inv g t) 13) = feeAt x (g.val * 32 + t.val) := by
    intro g t
    have hlt : g.val * 32 + t.val < 128 := (at_ g t).isLt
    refine input (inv g t) 0 (2 + (g.val * 32 + t.val)) 13 _ ?_ rfl
    rw [inputs, Nat.add_comm 2, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_ofFn, feeAt]
    simp [hlt]
  -- the scans
  have scanned : ∀ (g : Fin 4) (t : Fin 32), BitVec.ofNat 32 (o (inv g t) 14) =
      ((List.range t.val).map fun k => feeAt x (g.val * 32 + k)).sum := by
    intro g t
    have meeting : Meeting prog scanPt := by decide
    obtain ⟨b, hsite⟩ : ∃ b, siteAt prog scanPt.1.label scanPt.2 =
      some (.instr b (.group 97 (.arith .iAdd .exclusiveScan 0) [96])) := ⟨_, rfl⟩
    have hp : ∀ u : Fin 32, part s c x (0 : Fin 1) g scanPt u = true := fun u => all_scan _
    obtain ⟨j, ths, h3, h4⟩ := h2 (0 : Fin 1) g scanPt t (hp t) meeting b 97 _ [96] hsite
    have hj : ∀ u : Fin 32, Passes prog mem₀ dec (o (inv g u)) (lane₀ (at_ g u)) scanPt 14 (ths u) ∧ j u = 14 := by
      intro u
      have hu := h3 u (hp u)
      have key : j u = 14 := by
        have h12 := (laneRows_spec (lane_run (at_ g u) (o (inv g u)))).2 scanPt (j u) meeting
        rcases lane_collective (h12.2 ⟨ths u, by rw [← start_eq]; exact hu⟩) hsite with h | h
        · exact h.2.2.2
        · cases h.1
      exact ⟨by rw [← key, ← start_eq]; exact hu, key⟩
    have hred := scan_result (fun u => (hj u).1) t
    have h5 : groupEval (.arith .iAdd .exclusiveScan 0) (fun _ : Fin 32 => true) (fun u => operands [96] (ths u)) t =
        .ok (dec 97 (o (inv g t) (j t))) :=
      (congrArg (fun a : Fin 32 → Bool => groupEval (.arith .iAdd .exclusiveScan 0) a (fun u : Fin 32 => operands [96] (ths u)) t)
        (part_scan g)).symm.trans (h4 t (hp t))
    rw [hred, (hj t).2] at h5
    simp only [dec, Res.ok.injEq, Value.scalar.injEq, Scalar.u32.injEq] at h5
    rw [← h5, ← range_filter t.val 32 (Nat.le_of_lt t.isLt), ← finRange_sum (fun k => feeAt x (g.val * 32 + k))]
    congr 1
    exact List.map_congr_left fun u _ => fee g u
  -- the totals, across the barrier
  have handed : ∀ (g : Fin 4) (t : Fin 32), share (at_ g t) (o (inv g t)) =
      if t.val < g.val then ((List.range 32).map fun k => feeAt x (t.val * 32 + k)).sum else 0 := by
    intro g t
    have hp : picks (at_ g t) = decide (t.val < g.val) := by
      simp only [picks, at_div]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact iff_of_eq Nat.blt_eq
    rw [share, hp]
    by_cases hlt : t.val < g.val
    · simp only [hlt, decide_true, ite_true]
      have hp : picks (at_ g t) = true := by rw [hp, decide_eq_true_eq]; exact hlt
      let g' : Fin 4 := ⟨t.val, by omega⟩
      have hlast : last (at_ g' 31) = true := by simp only [last, at_div]; rfl
      have r := get_pick hp (o (inv g t))
      have w := get_total hlast (o (inv g' 31))
      rw [(at_div _ _).2] at r
      rw [(at_div _ _).1] at w
      have : loaded (o (inv g t) (barrierStep (at_ g t) + 5)) = total (o (inv g' 31)) := by
        refine loaded_of (read_shader he hb ho (a := inv g t) (b := inv g' 31) (p := 2) (q := 1) (l := spineAt t.val) (w := 4)
          (e := readLds (spineAt t.val) _) (f := writeLds (spineAt t.val) _) (by rw [ev]; exact r.1)
          (by rw [ev]; exact w.1) rfl rfl rfl (by rw [ev, ev, idx_inv, idx_inv, r.2, w.2]; omega) ?_)
        intro d q f w' u' hf hw _
        rw [ev] at hf
        rcases writer hf hw with ⟨rfl, h3, h4⟩ | ⟨-, h⟩
        · refine .inl ⟨idx_at ?_, Nat.le_refl _⟩
          have h5 := spineAt_inj h4
          show _ = t.val * 32 + 31
          omega
        · simp [spineAt, outAt] at h
      rw [this, total, scanned, fee]
      exact range_sum_succ (fun k => feeAt x (t.val * 32 + k)) 31
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
  -- the sums of the totals
  have carried : ∀ (g : Fin 4) (t : Fin 32), BitVec.ofNat 32 (o (inv g t) (carryStep (at_ g t))) = feesBefore x (g.val * 32) := by
    intro g t
    have meeting : Meeting prog carryPt := by decide
    obtain ⟨b, hsite⟩ : ∃ b, siteAt prog carryPt.1.label carryPt.2 =
      some (.instr b (.group 110 (.arith .iAdd .reduce 0) [109])) := ⟨_, rfl⟩
    have hp : ∀ u : Fin 32, part s c x (0 : Fin 1) g carryPt u = true := fun u => all_carry _
    obtain ⟨j, ths, h3, h4⟩ := h2 (0 : Fin 1) g carryPt t (hp t) meeting b 110 _ [109] hsite
    have hj : ∀ u : Fin 32, Passes prog mem₀ dec (o (inv g u)) (lane₀ (at_ g u)) carryPt (carryStep (at_ g u)) (ths u) ∧
        j u = carryStep (at_ g u) := by
      intro u
      have hu := h3 u (hp u)
      have key : j u = carryStep (at_ g u) := by
        have h12 := (laneRows_spec (lane_run (at_ g u) (o (inv g u)))).2 carryPt (j u) meeting
        rcases lane_collective (h12.2 ⟨ths u, by rw [← start_eq]; exact hu⟩) hsite with h | h
        · cases h.1
        · exact h.2.2.2
      exact ⟨by rw [← key, ← start_eq]; exact hu, key⟩
    have hred := carry_result (fun u => (hj u).1) t
    have h5 : groupEval (.arith .iAdd .reduce 0) (fun _ : Fin 32 => true) (fun u => operands [109] (ths u)) t =
        .ok (dec 110 (o (inv g t) (j t))) :=
      (congrArg (fun a : Fin 32 → Bool => groupEval (.arith .iAdd .reduce 0) a (fun u : Fin 32 => operands [109] (ths u)) t)
        (part_carry g)).symm.trans (h4 t (hp t))
    rw [hred, (hj t).2] at h5
    simp only [dec, Res.ok.injEq, Value.scalar.injEq, Scalar.u32.injEq] at h5
    rw [← h5, ← totals x g.val, ← masked_sum _ (n := 32) (by omega)]
    congr 1
    exact List.map_congr_left fun u _ => handed g u
  -- the result
  let g : Fin 4 := ⟨i.val / 32, by omega⟩
  let t : Fin 32 := ⟨i.val % 32, by omega⟩
  have hi : at_ g t = i := Fin.ext (by simp only [at_, g, t]; omega)
  obtain ⟨v, hv⟩ := output_cell (s := s) (c := c) (x := x) i
  have T := get_tail i (o (inv g t))
  have hs : loaded (o (inv g t) (carryStep i + 2)) = s.toBitVec :=
    input (inv g t) (outPos i - 2) 0 _ _ rfl (by rw [idx_inv, hi]; exact T.1)
  have hc : loaded (o (inv g t) (carryStep i + 6)) = c.toBitVec :=
    input (inv g t) (outPos i - 1) 1 _ _ rfl (by rw [idx_inv, hi]; exact T.2.1)
  have hout := host_reads he hb ho hostGrain (b := inv g t) (q := outPos i) (l := outAt i) (w := 4)
    (f := writeBuf (outAt i) _) (by rw [ev, idx_inv, hi]; exact T.2.2) rfl hv (by
      intro d r f w' u' hf hw
      rw [ev] at hf
      rcases writer hf hw with ⟨-, -, h⟩ | ⟨rfl, h⟩
      · simp [spineAt, outAt] at h
      · have h3 := outAt_inj h
        have h4 : idx d = i := Fin.ext h3.symm
        exact ⟨idx_at (by rw [h4, ← hi]; rfl), by rw [h4]; exact Nat.le_refl _⟩)
  have hcar := carried g t
  rw [hi] at hcar
  rw [hout, hs, hc, hcar, scanned, BitVec.add_assoc]
  have : feesBefore x (g.val * 32) + ((List.range t.val).map fun k => feeAt x (g.val * 32 + k)).sum = feesBefore x i := by
    rw [feesBefore, feesBefore, ← range_sum_add]
    congr 3
    simp only [g, t]; omega
  rw [this]

/-! ## Processing in order -/

/-- One transaction pays its fee into an accumulator that stops at `cap`. -/
def pay (cap acc fee : Nat) : Nat := min (acc + fee) cap

theorem foldl_pay (cap : Nat) : ∀ (l : List Nat) (a : Nat), l.foldl (pay cap) (min a cap) = min (a + l.sum) cap
  | [], a => by simp
  | f :: l, a => by
    rw [List.foldl_cons, show pay cap (min a cap) f = min (a + f) cap by simp only [pay]; omega, foldl_pay cap l,
      List.sum_cons, Nat.add_assoc]

theorem sum_toNat : ∀ (l : List (BitVec 32)), (l.map BitVec.toNat).sum < 2 ^ 32 → l.sum.toNat = (l.map BitVec.toNat).sum
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons] at h
    rw [List.sum_cons, BitVec.toNat_add, sum_toNat l (by omega), List.map_cons, List.sum_cons, Nat.mod_eq_of_lt h]

/-- The fees of the first `n` transactions as numbers. -/
def feeList (x : Fin 128 → UInt32) (n : Nat) : List Nat := (List.range n).map fun k => (feeAt x k).toNat

/-- **The scan is what processing the transactions one after another gives**: transaction `i` sees the accumulator as the
`i` transactions before it leave it. The start value and the fees together must fit 32 bits. -/
theorem correct_sequential {pol : SimtStepPolicy} {R : (dispatch s c x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch s c x) R ex) (i : Fin 128) (hsum : s.toNat + (feeList x i).sum < 2 ^ 32) :
    (R.out (outAt i)).toNat = (feeList x i).foldl (pay c.toNat) (min s.toNat c.toNat) := by
  have h1 : (feesBefore x i).toNat = (feeList x i).sum := by
    have h : feeList x i = ((List.range i).map (feeAt x)).map BitVec.toNat := by simp [feeList, Function.comp_def]
    rw [feesBefore, sum_toNat _ (by rw [← h]; omega), h]
  have h2 : (s.toBitVec + feesBefore x i).toNat = s.toNat + (feeList x i).sum := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt hsum
  rw [foldl_pay, correct he i]
  have h3 : ∀ a : BitVec 32, (word a).toNat = a.toNat := by
    intro a
    have := a.isLt
    show (a.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth]; omega
  rw [h3, umin, BitVec.ule, h2]
  have h4 : c.toBitVec.toNat = c.toNat := rfl
  rw [h4]
  split
  · rename_i h; rw [h2]; simp only [decide_eq_true_eq] at h; omega
  · rename_i h; rw [h4]; simp only [decide_eq_true_eq] at h; omega

/-! ## Executions exist -/

theorem scheduled (s c : UInt32) (x : Fin 128 → UInt32) :
    Scheduled (dispatch s c x) mem₀ (fun _ => dec) (fun _ => [barrierPt]) where
  steady := .of_prog (by show steady prog = true; decide +kernel)
  buffers := rfl
  distinct := extent_distinct s c x
  barriers a o K es l h := by
    rw [start_lane] at h
    refine (barriers_of_rows (lane_run (idx a) o) h).trans ?_
    show ([scanPt, barrierPt, carryPt].filter (wgPoint prog)) = [barrierPt]
    decide +kernel

/-- **The dispatch has an execution**, for all inputs and under every subgroup model. -/
theorem inhabited (s c : UInt32) (x : Fin 128 → UInt32) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (dispatch s c x) R ex := (certified s c x).inhabited (scheduled s c x) pol

#leanspv_verify_axioms inhabited
#leanspv_verify_axioms sound
#leanspv_verify_axioms correct
#leanspv_verify_axioms correct_sequential

end LeanSpv.Verify.FissionScan
