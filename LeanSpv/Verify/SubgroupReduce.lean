import LeanSpv.Verify.Inhabited
import LeanSpv.Verify.Lanes
import LeanSpv.Verify.SubgroupReduceBinary

/-!
# A Wave32 reduction across subgroups (`LeanSpv.Verify.SubgroupReduce`)

`tests/shaders/subgroup_reduce.comp`, compiled by `glslc -O`: 64 invocations in two subgroups of 32 add up 64
words. Each subgroup reduces its 32 with `OpGroupNonUniformIAdd`; lane 0 leaves the partial sum in shared
memory; after `barrier()` invocation 0 adds the two and stores the total.

Lanes take different paths, and what lane 0 stores depends on what the other 31 lanes load. The proof looks at
each lane alone, with the result of the reduction as an unknown (`lane_run`), and gets that result from
`Certified.runs`.

* `binary`: the words of the `.spv` file decode, validate and lift to `entry`;
* `sound`: no undefined behaviour and no data race, in any execution, under any subgroup model;
* `correct`: the host reads the sum of the 64 words.
-/

namespace LeanSpv.Verify.SubgroupReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-! ## The dispatch -/

/-- One workgroup of two subgroups of 32, for the inputs `x`. -/
def dispatch (x : Fin 64 → UInt32) : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 2
  sgSize := 32
  regs w g t := entry.regs 32 w g t
  mem := [
    .ofWords .storageBuffer 0 .u32 (List.ofFn fun i => some ((x i).toBitVec.setWidth 64)),
    .ofWords .workgroup 33 .u32 (List.replicate 2 none),
    .ofWords .storageBuffer 1 .u32 [some 0]]

/-- Memory of the right extent. -/
def mem₀ : Mem := (dispatch fun _ => 0).mem

theorem extent (x : Fin 64 → UInt32) : SameShape (dispatch x).mem mem₀ := by
  simp only [SameShape, mem₀, dispatch, bufShape, frozen, Buffer.ofWords, flatMap_elemBytes_length, List.map_cons,
    List.map_nil, List.length_ofFn]

theorem extent_distinct (x : Fin 64 → UInt32) : Distinct (dispatch x) := by
  show Distinct (dispatch fun _ => 0)
  decide

/-! ## One lane -/

def inAt (k : Nat) : MemLoc := ⟨.storageBuffer, 0, 4 * k⟩
def partAt (g : Nat) : MemLoc := ⟨.workgroup, 33, 4 * g⟩
def sumAt : MemLoc := ⟨.storageBuffer, 1, 0⟩

/-- The result of the reduction is a 32-bit word. -/
def dec : Results := fun _ rv => .scalar (.u32 (BitVec.ofNat 32 rv))

/-- Lane `t` of subgroup `g` at the start. -/
def lane₀ (i : Fin 64) : Thread :=
  { dyn := .entry 55, regs := entry.regs 32 0 (i.val / 32) (i.val % 32) }

/-- The first lane of each subgroup stores a partial sum, and invocation 0 adds them up. -/
def leads (i : Fin 64) : Bool := i.val % 32 == 0

def steps (i : Fin 64) : Nat := 22 + (if leads i then 5 else 0) + if i.val = 0 then 9 else 0

/-- The events of invocation `i`. Step 11 loads the input, step 12 is the reduction, and steps 27 and 29 load the
partial sums. -/
def evs (i : Fin 64) (o : Nat → Oracle) : List LaneEvent :=
  readBuf (inAt i) (loadedWord (o 11)) ::
    (if leads i then [writeLds (partAt (i.val / 32)) (word (BitVec.ofNat 32 (o 12)))] else []) ++ barrier ::
    if i.val = 0 then [readLds (partAt 0) (loadedWord (o 27)), readLds (partAt 1) (loadedWord (o 29)),
      writeBuf sumAt (word (loaded (o 27) + loaded (o 29)))] else []

/-- The reduction, in the block after the entry, and the barrier, in the block where the lanes meet again. -/
def reductionPt : Dyn × Nat := (.step (.entry 55) 59, 4)
def barrierPt : Dyn × Nat := (.merge (.step (.entry 55) 59) 69, 1)

/-- Where invocation `i` meets the others of its subgroup, and at which steps. -/
def rows (i : Fin 64) : List ((Dyn × Nat) × Nat) :=
  [(reductionPt, 12), (barrierPt, if leads i then 22 else 17)]

/-- **The symbolic run of every invocation**, whatever its loads and the reduction return. -/
theorem lane_run (i : Fin 64) (o : Nat → Oracle) :
    laneRows prog mem₀ dec o (steps i) (lane₀ i) = some (false, evs i o, rows i) :=
  of_table (f := fun i => laneRows prog mem₀ dec o (steps i) (lane₀ i)) (g := fun i => some (false, evs i o, rows i))
    (by kernel_rfl) i

/-- What each lane brings to the reduction. -/
theorem lane_operand (i : Fin 64) (o : Nat → Oracle) :
    (laneN prog mem₀ dec o 12 (lane₀ i)).map (fun r => operands [62] r.1) = some [.scalar (.u32 (loaded (o 11)))] :=
  of_table (f := fun i => (laneN prog mem₀ dec o 12 (lane₀ i)).map fun r => operands [62] r.1)
    (g := fun _ => some [.scalar (.u32 (loaded (o 11)))]) (by kernel_rfl) i

/-- The only collective on a path is the reduction, at step 12. -/
theorem lane_collective {i : Fin 64} {p : Dyn × Nat} {j : Nat} {b : Block Instr} {r : Id} {op : GroupInstr} {args : List Id}
    (h : (p, j) ∈ rows i) (hs : siteAt prog p.1.label p.2 = some (.instr b (.group r op args))) :
    p = reductionPt ∧ r = 63 ∧ op = .arith .iAdd .reduce 0 ∧ args = [62] ∧ j = 12 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · cases hs; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases hs

theorem all_reduce (i : Fin 64) : visits (rows i) reductionPt = true := visits_iff.2 ⟨12, List.mem_cons_self ..⟩

/-! ## The dispatch is certified -/

variable {x : Fin 64 → UInt32}

/-- Index of an invocation. -/
def idx (a : Inv (dispatch x)) : Fin 64 :=
  ⟨a.g.val * 32 + a.t.val, by have h1 : a.g.val < 2 := a.g.isLt; have h2 : a.t.val < 32 := a.t.isLt; omega⟩

def inv (g : Fin 2) (t : Fin 32) : Inv (dispatch x) := ⟨(0 : Fin 1), g, t⟩

theorem idx_inv (g : Fin 2) (t : Fin 32) : (idx (inv g t : Inv (dispatch x))).val = g.val * 32 + t.val := rfl

theorem inv_eq (a : Inv (dispatch x)) : a = inv a.g a.t := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem start_lane (a : Inv (dispatch x)) : ((dispatch x).start a.w a.g).core.threads a.t = lane₀ (idx a) := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h1 : (g.val * 32 + t.val) / 32 = g.val := by have : t.val < 32 := t.isLt; omega
  have h2 : (g.val * 32 + t.val) % 32 = t.val := by have : t.val < 32 := t.isLt; omega
  simp only [lane₀, idx, h1, h2]
  rfl

/-- Who may write a word: the first lane of subgroup `g` its partial sum before the barrier, and invocation 0 the
total. -/
def ownership (x : Fin 64 → UInt32) : Ownership (dispatch x) where
  grain _ _ := 4
  owner l z :=
    if l = partAt 0 then if z = (0, 0) then some (inv 0 0) else none
    else if l = partAt 1 then if z = (0, 0) then some (inv 1 0) else none
    else if l = sumAt then some (inv 0 0) else none

theorem allowed (g : Fin 2) (t : Fin 32) (o : Nat → Oracle) :
    (ownership x).allowsAll (inv g t) (evs (idx (inv g t : Inv (dispatch x))) o) = true := by
  have h : ∀ g : Fin 2, (List.finRange 32).map (fun t => (ownership x).allowsAll (inv g t)
      (evs (idx (inv g t : Inv (dispatch x))) o)) = (List.finRange 32).map fun _ => true := by
    intro g
    match g with
    | 0 => kernel_rfl
    | 1 => kernel_rfl
  exact of_table (h g) t

def part (x : Fin 64 → UInt32) (_ : Fin (dispatch x).numWg) (g : Fin (dispatch x).sgPerWg) (p : Dyn × Nat)
    (t : Fin (dispatch x).sgSize) : Bool := visits (rows (idx (inv g t : Inv (dispatch x)))) p

theorem rows_ok (g : Fin 2) : rowsOk ((dispatch x).env 0 g) prog
    (fun t : Fin 32 => rows (idx (inv g t : Inv (dispatch x)))) = true := by
  match g with
  | 0 => kernel_rfl
  | 1 => kernel_rfl

/-- The operands of the reduction in a subgroup whose lanes run with the oracles `o`. -/
theorem reduction {o : Fin 32 → Nat → Oracle} {ths : Fin 32 → Thread} {g : Fin 2}
    (h : ∀ t : Fin 32, Passes prog mem₀ dec (o t) (lane₀ (idx (inv g t : Inv (dispatch x)))) reductionPt 12 (ths t)) (t : Fin 32) :
    groupEval (.arith .iAdd .reduce 0) (fun _ => true) (fun u => operands [62] (ths u)) t =
      .ok (.scalar (.u32 ((List.finRange 32).map fun u => loaded (o u 11)).sum)) := by
  have hall : lanes (fun _ : Fin 32 => true) = List.finRange 32 := List.filter_eq_self.mpr fun _ _ => rfl
  rw [reduce_iAdd (v := fun u => loaded (o u 11)) t rfl, hall]
  intro u _
  obtain ⟨⟨es, hu⟩, -⟩ := h u
  have := lane_operand (idx (inv g u : Inv (dispatch x))) (o u)
  rw [hu] at this
  exact Option.some.inj this

theorem part_reduce (g : Fin 2) : (fun t : Fin 32 => visits (rows (idx (inv g t : Inv (dispatch x)))) reductionPt) =
    fun _ => true := by
  funext t
  exact all_reduce _

theorem start_eq (x : Fin 64 → UInt32) (g : Fin 2) (t : Fin 32) : ((dispatch x).start 0 g.val).core.threads t =
    lane₀ (idx (inv g t : Inv (dispatch x))) := start_lane (inv g t)

/-- In each subgroup all lanes come to the reduction, and to the barrier. -/
theorem lanes_meet (x : Fin 64 → UInt32) (g : Fin 2) : Meets (n := 32) ((dispatch x).env 0 g.val) prog mem₀ (fun _ => dec)
    ((dispatch x).start 0 g.val).core.threads
    (fun p t => visits (rows (idx (inv g t : Inv (dispatch x)))) p) := by
  refine Meets.of_rows (K := fun t => steps (idx (inv g t : Inv (dispatch x)))) (fun t o => ?_) (rows_ok g) ?_
  · rw [start_eq]; exact ⟨_, lane_run _ o⟩
  · intro p b r op args hsite o j ths hp t ht
    have hc : ∀ t : Fin 32, visits (rows (idx (inv g t : Inv (dispatch x)))) p = true →
        p = reductionPt ∧ r = 63 ∧ op = .arith .iAdd .reduce 0 ∧ args = [62] ∧ j t = 12 :=
      fun t ht => lane_collective (hp t ht).1 hsite
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hc t ht
    have hred := reduction (x := x) (g := g) (o := o) (ths := ths) (fun u => by
      have h1 : Passes prog mem₀ dec (o u) (((dispatch x).start 0 g.val).core.threads u) reductionPt (j u) (ths u) :=
        (hp u (all_reduce _)).2
      rw [(hc u (all_reduce _)).2.2.2.2, start_eq] at h1
      exact h1) t
    refine ⟨((List.finRange 32).map fun u => loaded (o u 11)).sum.toNat, ?_⟩
    rw [part_reduce]
    refine hred.trans ?_
    simp only [dec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem certified (x : Fin 64 → UInt32) : Certified (dispatch x) mem₀ (fun _ => dec) (part x) (ownership x) where
  extent := extent x
  barriers := by show fullBarriers prog = true; decide
  meets w g := by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact lanes_meet x g
  owned a o K r hr hf := by
    rw [start_lane] at hr
    rw [rows_run (lane_run (idx a) o) hr hf]
    apply Ownership.ok_of_allowsAll
    rw [inv_eq a]
    exact allowed a.g a.t o

/-- **No undefined behaviour, no data race**, in any execution under any subgroup model. -/
theorem sound (x : Fin 64 → UInt32) :
    (∀ pol (w : Fin 1) (g : Fin 2), Safe pol ((dispatch x).env w g) prog ((dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}, VulkanDispatchExec pol (dispatch x) R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex :=
  have h := kernel_sound binary rfl (certified x)
  ⟨h.2.1, fun he => ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-! ## The sum -/

theorem writes (i : Fin 64) (o : Nat → Oracle) : writesAt (evs i o) =
    (if leads i then [(1, partAt (i.val / 32))] else []) ++ if i.val = 0 then [(5, sumAt)] else [] :=
  of_table (f := fun i => writesAt (evs i o)) (g := fun i => (if leads i then [(1, partAt (i.val / 32))] else []) ++
    if i.val = 0 then [(5, sumAt)] else []) (by kernel_rfl) i

/-- Every word is written once. -/
theorem writer {i : Fin 64} {o : Nat → Oracle} {p : Nat} {e : LaneEvent} {l : MemLoc} {w : Nat} {v : UInt64}
    (h : (evs i o)[p]? = some e) (hw : writeOf e.kind = some (l, w, v)) :
    (p = 1 ∧ i.val % 32 = 0 ∧ l = partAt (i.val / 32)) ∨ (p = 5 ∧ i.val = 0 ∧ l = sumAt) := by
  have hm := mem_writesAt h hw
  rw [writes, List.mem_append] at hm
  rcases hm with hm | hm
  · split at hm
    · rename_i hl
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      exact .inl ⟨hm.1, by simpa [leads] using hl, hm.2⟩
    · cases hm
  · split at hm
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      exact .inr ⟨hm.1, by assumption, hm.2⟩
    · cases hm

theorem partAt_inj {g g' : Nat} (h : partAt g = partAt g') : g = g' := by
  simp only [partAt, MemLoc.mk.injEq, true_and] at h; omega

theorem input_cell (i : Fin 64) : (inAt i, 4, some (word (x i).toBitVec)) ∈ (dispatch x).cells := by
  have h := mem_cells (D := dispatch x) (sc := .storageBuffer) (bi := 0) (i := i.val)
    (cs := List.ofFn fun i => some ((x i).toBitVec.setWidth 64)) (c := some ((x i).toBitVec.setWidth 64))
    (List.mem_cons_self ..) rfl (fun v hv => by
      simp only [List.mem_ofFn, Option.some.injEq] at hv
      obtain ⟨i, rfl⟩ := hv
      exact ElemTy.trunc_u32 _) (by simp only [List.getElem?_ofFn, i.isLt, dite_true])
  rw [inAt, Nat.mul_comm]
  exact h

theorem output_cell : ∃ c, (sumAt, 4, c) ∈ (dispatch x).cells :=
  ⟨_, mem_cells (D := dispatch x) (sc := .storageBuffer) (bi := 1) (i := 0) (cs := [some 0]) (c := some 0)
    (by simp [dispatch]) rfl (fun v hv => by simp only [List.mem_singleton, Option.some.injEq] at hv; subst hv; rfl) rfl⟩

theorem hostGrain : (ownership x).HostGrain := fun _ _ _ => rfl

/-- The 64 inputs, subgroup by subgroup. -/
theorem split_sum (x : Fin 64 → UInt32) : ((List.finRange 64).map x).sum.toBitVec =
    ((List.finRange 32).map fun t => (x (idx (inv 0 t : Inv (dispatch x)))).toBitVec).sum +
      ((List.finRange 32).map fun t => (x (idx (inv 1 t : Inv (dispatch x)))).toBitVec).sum := by
  rw [sum_toBitVec, ← sum_append]
  rfl

/-- **Every consistent execution computes the sum**, under every subgroup model: after the dispatch the host reads
the sum of the 64 inputs, modulo `2^32`. -/
theorem correct {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch x) R ex) : R.out sumAt = ((List.finRange 64).map x).sum.toUInt64 := by
  have C := certified x
  have hb := C.barriers
  have ho := C.owned_runs he
  obtain ⟨o, h1, h2⟩ := C.runs he
  have ev : ∀ a, events R a = evs (idx a) (o a) := by
    intro a
    obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    rw [start_lane] at hr
    rw [← hev]; exact rows_run (lane_run (idx a) (o a)) hr hf
  -- the inputs
  have input : ∀ a, loaded (o a 11) = (x (idx a)).toBitVec := by
    intro a
    refine loaded_of (read_host he hb ho hostGrain (extent_distinct x) (a := a) (p := 0) (l := inAt (idx a)) (w := 4)
      (e := readBuf (inAt (idx a)) (loadedWord (o a 11))) (by rw [ev]; rfl) rfl (input_cell _) ?_)
    intro c r g w' u' hg hw
    rw [ev] at hg
    rcases writer hg hw with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [inAt, partAt, sumAt] at h
  -- the reductions
  have reduced : ∀ (g : Fin 2) (t : Fin 32), BitVec.ofNat 32 (o (inv g t) 12) =
      ((List.finRange 32).map fun u => (x (idx (inv g u : Inv (dispatch x)))).toBitVec).sum := by
    intro g t
    have meeting : Meeting prog reductionPt := by decide
    have hsite : ∃ b, siteAt prog reductionPt.1.label reductionPt.2 = some (.instr b (.group 63 (.arith .iAdd .reduce 0) [62])) := ⟨_, rfl⟩
    obtain ⟨b, hsite⟩ := hsite
    have hp : ∀ u : Fin 32, part x (0 : Fin 1) g reductionPt u = true := fun u => all_reduce _
    obtain ⟨j, ths, h3, h4⟩ := h2 (0 : Fin 1) g reductionPt t (hp t) meeting b 63 _ [62] hsite
    have hj : ∀ u : Fin 32, Passes prog mem₀ dec (o (inv g u)) (lane₀ (idx (inv g u : Inv (dispatch x)))) reductionPt 12 (ths u) := by
      intro u
      have hu := h3 u (hp u)
      have key : j u = 12 := by
        have h12 := (laneRows_spec (lane_run (idx (inv g u : Inv (dispatch x))) (o (inv g u)))).2 reductionPt (j u) meeting
        exact (lane_collective (h12.2 ⟨ths u, by rw [← start_eq]; exact hu⟩) hsite).2.2.2.2
      rw [← key, ← start_eq]; exact hu
    have hred := reduction (x := x) hj t
    have hpart : (part x (0 : Fin 1) g reductionPt : Fin 32 → Bool) = fun _ => true := part_reduce g
    have h5 : groupEval (.arith .iAdd .reduce 0) (fun _ : Fin 32 => true) (fun u => operands [62] (ths u)) t =
        .ok (dec 63 (o (inv g t) (j t))) :=
      (congrArg (fun a : Fin 32 → Bool => groupEval (.arith .iAdd .reduce 0) a (fun u : Fin 32 => operands [62] (ths u)) t)
        hpart).symm.trans (h4 t (hp t))
    rw [hred] at h5
    have hjt : j t = 12 := (C.meets (0 : Fin 1) g).once t (o (inv g t)) reductionPt _ _ _ _ meeting (h3 t (hp t)) (by
      show Passes prog mem₀ dec (o (inv g t)) (((dispatch x).start 0 g.val).core.threads t) reductionPt 12 (ths t)
      rw [start_eq]; exact hj t)
    rw [hjt] at h5
    simp only [dec, Res.ok.injEq, Value.scalar.injEq, Scalar.u32.injEq] at h5
    rw [← h5]
    congr 1
    exact List.map_congr_left fun u _ => input (inv g u)
  -- the partial sums, across the barrier
  have handed : ∀ (g : Fin 2) (k : Nat), k = 27 + 2 * g.val →
      loaded (o (inv 0 0) k) = BitVec.ofNat 32 (o (inv g 0) 12) := by
    intro g k hk
    refine loaded_of (read_shader he hb ho (a := inv 0 0) (b := inv g 0) (p := 3 + g.val) (q := 1) (l := partAt g) (w := 4)
      (e := readLds (partAt g) (loadedWord (o (inv 0 0) k)))
      (f := writeLds (partAt g) (word (BitVec.ofNat 32 (o (inv g 0) 12)))) ?_ ?_ rfl rfl rfl ?_ ?_)
    · subst hk
      rw [ev]
      match g with
      | 0 => kernel_rfl
      | 1 => kernel_rfl
    · rw [ev]
      match g with
      | 0 => kernel_rfl
      | 1 => kernel_rfl
    · rw [ev, ev]
      match g with
      | 0 => exact (by kernel_rfl : Nat.ble 1 1 = true) |> Nat.le_of_ble_eq_true
      | 1 => exact (by kernel_rfl : Nat.ble 1 1 = true) |> Nat.le_of_ble_eq_true
    · intro c r f w' u' hf hw _
      rw [ev] at hf
      rcases writer hf hw with ⟨rfl, h3, h4⟩ | ⟨-, -, h⟩
      · refine .inl ⟨?_, Nat.le_refl _⟩
        have h5 := partAt_inj h4
        have hc := inv_eq c
        have hv : (idx c).val = c.g.val * 32 + c.t.val := rfl
        have ht : c.t.val < 32 := c.t.isLt
        rw [hc]
        have e1 : c.g = g := Fin.ext (by omega)
        have e2 : c.t = (0 : Fin 32) := Fin.ext (by show c.t.val = 0; omega)
        rw [e1, e2]
      · simp [partAt, sumAt] at h
  -- the total
  obtain ⟨c, hc⟩ := output_cell (x := x)
  have hout := host_reads he hb ho hostGrain (b := inv 0 0) (q := 5) (l := sumAt) (w := 4)
    (f := writeBuf sumAt (word (loaded (o (inv 0 0) 27) + loaded (o (inv 0 0) 29)))) (by rw [ev]; kernel_rfl) rfl hc (by
      intro c r f w' u' hf hw
      rw [ev] at hf
      rcases writer hf hw with ⟨-, -, h⟩ | ⟨rfl, h3, -⟩
      · simp [partAt, sumAt] at h
      · refine ⟨?_, Nat.le_refl _⟩
        have hv : (idx c).val = c.g.val * 32 + c.t.val := rfl
        have hc := inv_eq c
        rw [hc]
        have e1 : c.g = (0 : Fin 2) := Fin.ext (by show c.g.val = 0; omega)
        have e2 : c.t = (0 : Fin 32) := Fin.ext (by show c.t.val = 0; omega)
        rw [e1, e2])
  rw [hout, handed 0 27 rfl, handed 1 29 rfl, reduced, reduced, ← split_sum, word_toUInt64]

/-! ## Executions exist -/

theorem scheduled (x : Fin 64 → UInt32) : Scheduled (dispatch x) mem₀ (fun _ => dec) (fun _ => [barrierPt]) where
  steady := .of_prog (by show steady prog = true; decide +kernel)
  buffers := rfl
  distinct := extent_distinct x
  barriers a o K es l h := by
    rw [start_lane] at h
    refine (barriers_of_rows (lane_run (idx a) o) h).trans ?_
    show ([reductionPt, barrierPt].filter (wgPoint prog)) = [barrierPt]
    decide +kernel

/-- **The dispatch has an execution**, for all inputs and under every subgroup model. -/
theorem inhabited (x : Fin 64 → UInt32) (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol (dispatch x) R ex :=
  (certified x).inhabited (scheduled x) pol

#leanspv_verify_axioms inhabited
#leanspv_verify_axioms sound
#leanspv_verify_axioms correct

end LeanSpv.Verify.SubgroupReduce
