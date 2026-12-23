import LeanSpv.Verify.Inhabited
import LeanSpv.Verify.Gf2_64ClmulLanes

/-!
# A butterfly over GF(2^64) (`LeanSpv.Verify.Gf2_64Clmul`)

`tests/shaders/gf2_64_butterfly.comp`, compiled by `glslc -O`: one layer of the additive FFT behind binary-field
polynomial commitments. Each of 32 invocations replaces a pair `(e, o)` by `(e + w o, e + w o + o)` for its twiddle
`w`. GPUs have no carry-less multiplication, so the product is computed four bits at a time in a loop, with a branch
that avoids an undefined shift by 64.

* `binary`: the words of the `.spv` file decode, validate and lift to `entry`;
* `sound`: no undefined behaviour and no data race, in any execution, under any subgroup model;
* `correct`: the host reads the butterfly, with the product of `Gf2_64.gfMul`.
-/

namespace LeanSpv.Verify.Gf2_64Clmul

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift LeanSpv.Verify.Gf2_64

variable {tw : Fin 32 → BitVec 64} {x : Fin 64 → BitVec 64}

/-! ## The dispatch is certified -/

def inv (t : Fin 32) : Inv (dispatch tw x) := ⟨(0 : Fin 1), (0 : Fin 1), t⟩

theorem inv_eq (a : Inv (dispatch tw x)) : a = inv a.t := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : g = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem start_eq (t : Fin 32) : ((dispatch tw x).start 0 0).core.threads t = lane₀ t := rfl

theorem start_lane (a : Inv (dispatch tw x)) : ((dispatch tw x).start a.w a.g).core.threads a.t = lane₀ a.t.val := by
  rw [inv_eq a]; exact start_eq a.t

/-- Lane `n / 2` may write word `n` of the pairs. -/
def ownership (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : Ownership (dispatch tw x) where
  grain _ _ := 8
  owner l _ := if l.binding = 1 then some (inv ⟨l.byteAddr / 16 % 32, by omega⟩) else none

theorem allowed (t : Fin 32) (o : Nat → Oracle) : (ownership tw x).allowsAll (inv t) (evs t o) = true :=
  of_table (f := fun t : Fin 32 => (ownership tw x).allowsAll (inv t) (evs t o)) (g := fun _ => true) (by kernel_rfl) t

theorem lanes_meet (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : Meets (n := 32) ((dispatch tw x).env 0 0) prog mem₀
    (fun _ => dec) ((dispatch tw x).start 0 0).core.threads (fun p _ => visits [] p) :=
  .of_rows_barriers (K := fun _ => 844) (rows := fun _ => []) (by decide)
    (fun t o => ⟨_, by rw [start_eq]; exact lane_run t.isLt o⟩) (by kernel_rfl)

theorem certified (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : Certified (dispatch tw x) mem₀ (fun _ => dec)
    (fun _ _ p _ => visits [] p) (ownership tw x) where
  extent := extent tw x
  barriers := by show fullBarriers prog = true; decide
  meets w g := by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : g = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact lanes_meet tw x
  owned a o K r hr hf := by
    rw [start_lane] at hr
    rw [rows_run (lane_run a.t.isLt o) hr hf]
    apply Ownership.ok_of_allowsAll
    rw [inv_eq a]
    exact allowed a.t o

/-- **No undefined behaviour, no data race**, in any execution under any subgroup model. -/
theorem sound (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) :
    (∀ pol (w g : Fin 1), Safe pol ((dispatch tw x).env w g) prog ((dispatch tw x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (dispatch tw x).Runs} {ex : Memory.Exec}, VulkanDispatchExec pol (dispatch tw x) R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex :=
  have h := kernel_sound binary rfl (certified tw x)
  ⟨h.2.1, fun he => ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-! ## The butterfly -/

theorem writes (t : Fin 32) (o : Nat → Oracle) :
    writesAt (evs t o) = [(3, dataAt (2 * t)), (4, dataAt (2 * t + 1))] :=
  of_table (f := fun t : Fin 32 => writesAt (evs t o)) (g := fun t => [(3, dataAt (2 * t)), (4, dataAt (2 * t + 1))])
    (by kernel_rfl) t

/-- Every word is written once. -/
theorem writer {t : Fin 32} {o : Nat → Oracle} {p : Nat} {e : LaneEvent} {l : MemLoc} {w : Nat} {v : UInt64}
    (h : (evs t o)[p]? = some e) (hw : writeOf e.kind = some (l, w, v)) :
    (p = 3 ∧ l = dataAt (2 * t)) ∨ (p = 4 ∧ l = dataAt (2 * t + 1)) := by
  have hm := mem_writesAt h hw
  rw [writes] at hm
  simpa using hm

theorem dataAt_inj {n m : Nat} (h : dataAt n = dataAt m) : n = m := by
  simp only [dataAt, MemLoc.mk.injEq, true_and] at h; omega

theorem tw_cell (n : Fin 32) : (twAt n, 8, some ⟨tw n⟩) ∈ (dispatch tw x).cells := by
  have h := mem_cells (D := dispatch tw x) (sc := .storageBuffer) (bi := 0) (i := n.val) (cs := List.ofFn fun i => some (tw i))
    (c := some (tw n)) (List.mem_cons_self ..) rfl (fun v _ => ElemTy.trunc_u64 v)
    (by simp only [List.getElem?_ofFn, n.isLt, dite_true])
  rw [twAt, Nat.mul_comm]
  exact h

theorem data_cell (n : Fin 64) : (dataAt n, 8, some ⟨x n⟩) ∈ (dispatch tw x).cells := by
  have h := mem_cells (D := dispatch tw x) (sc := .storageBuffer) (bi := 1) (i := n.val) (cs := List.ofFn fun i => some (x i))
    (c := some (x n)) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl (fun v _ => ElemTy.trunc_u64 v)
    (by simp only [List.getElem?_ofFn, n.isLt, dite_true])
  rw [dataAt, Nat.mul_comm]
  exact h

theorem hostGrain : (ownership tw x).HostGrain := fun _ _ _ => rfl

theorem extent_distinct (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : Distinct (dispatch tw x) := by
  show ([(StorageClass.storageBuffer, 0), (.storageBuffer, 1)] : List (StorageClass × Nat)).Nodup
  decide

/-- **Every consistent execution computes the butterfly**, under every subgroup model: for the pair `(e, o)` and the
twiddle `w` of invocation `t`, the host reads `e + w o` and `e + w o + o`. -/
theorem correct {pol : SimtStepPolicy} {R : (dispatch tw x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch tw x) R ex) (t : Fin 32) :
    R.out (dataAt (2 * t)) = ⟨x ⟨2 * t, by omega⟩ ^^^ gfMul (tw t) (x ⟨2 * t + 1, by omega⟩)⟩ ∧
    R.out (dataAt (2 * t + 1)) = ⟨x ⟨2 * t, by omega⟩ ^^^ gfMul (tw t) (x ⟨2 * t + 1, by omega⟩) ^^^ x ⟨2 * t + 1, by omega⟩⟩ := by
  have C := certified tw x
  have hb := C.barriers
  have ho := C.owned_runs he
  obtain ⟨o, h1, -⟩ := C.runs he
  have ev : ∀ a, events R a = evs a.t (o a) := by
    intro a
    obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    rw [start_lane] at hr
    rw [← hev]; exact rows_run (lane_run a.t.isLt (o a)) hr hf
  have same : ∀ c : Inv (dispatch tw x), c.t.val = t.val → c = inv t := fun c h => by rw [inv_eq c, Fin.ext h]
  -- the inputs: a lane overwrites its pair after it has read it
  have hw : loaded64 (o (inv t) 7) = tw t := by
    have := read_host he hb ho hostGrain (extent_distinct tw x) (a := inv t) (p := 0) (l := twAt t) (w := 8)
      (e := readBuf64 (twAt t) (loaded64 (o (inv t) 7))) (by rw [ev]; rfl) rfl (tw_cell t) (by
        intro c r g w' u' hg hw
        rw [ev] at hg
        rcases writer hg hw with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [twAt, dataAt] at h)
    exact congrArg UInt64.toBitVec this
  have hd : ∀ (n k : Nat) (hn : n < 2), (evs t (o (inv t)))[k]? =
      some (readBuf64 (dataAt (2 * t + n)) (loaded64 (o (inv t) (7 + 3 * k)))) → k < 3 →
      loaded64 (o (inv t) (7 + 3 * k)) = x ⟨2 * t + n, by omega⟩ := by
    intro n k hn hget hk
    have := read_host he hb ho hostGrain (extent_distinct tw x) (a := inv t) (p := k) (l := dataAt (2 * t + n)) (w := 8)
      (e := readBuf64 (dataAt (2 * t + n)) (loaded64 (o (inv t) (7 + 3 * k)))) (by rw [ev]; exact hget) rfl
      (data_cell ⟨2 * t + n, by omega⟩) (by
        intro c r g w' u' hg hw
        rw [ev] at hg
        rcases writer hg hw with ⟨h3, h⟩ | ⟨h3, h⟩ <;> have h := dataAt_inj h <;> exact ⟨same c (by omega), by omega⟩)
    exact congrArg UInt64.toBitVec this
  have h0 : loaded64 (o (inv t) 10) = x ⟨2 * t, by omega⟩ := hd 0 1 (by omega) rfl (by omega)
  have h1 : loaded64 (o (inv t) 13) = x ⟨2 * t + 1, by omega⟩ := hd 1 2 (by omega) rfl (by omega)
  -- the outputs
  have out : ∀ (n : Nat) (hn : n < 2) (v : BitVec 64), (evs t (o (inv t)))[3 + n]? = some (writeBuf64 (dataAt (2 * t + n)) v) →
      R.out (dataAt (2 * t + n)) = ⟨v⟩ := by
    intro n hn v hget
    refine host_reads he hb ho hostGrain (b := inv t) (q := 3 + n) (l := dataAt (2 * t + n)) (w := 8)
      (f := writeBuf64 (dataAt (2 * t + n)) v) (by rw [ev]; exact hget) rfl (data_cell ⟨2 * t + n, by omega⟩) ?_
    intro c r g w' u' hg hw
    rw [ev] at hg
    rcases writer hg hw with ⟨h3, h⟩ | ⟨h3, h⟩ <;> have h := dataAt_inj h <;> exact ⟨same c (by omega), by omega⟩
  have o0 := out 0 (by omega) _ rfl
  have o1 := out 1 (by omega) _ rfl
  rw [hw, h0, h1, reduce_clmul] at o0 o1
  exact ⟨o0, o1⟩

/-! ## Executions exist -/

theorem scheduled (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : Scheduled (dispatch tw x) mem₀ (fun _ => dec) (fun _ => []) where
  steady := .of_prog (by show steady prog = true; decide +kernel)
  buffers := rfl
  distinct := extent_distinct tw x
  barriers a o K es l h := by
    rw [start_lane] at h
    exact barriers_of_rows (lane_run a.t.isLt o) h

/-- **The dispatch has an execution**, for all inputs and under every subgroup model. -/
theorem inhabited (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol (dispatch tw x) R ex :=
  (certified tw x).inhabited (scheduled tw x) pol

#leanspv_verify_axioms inhabited
#leanspv_verify_axioms sound
#leanspv_verify_axioms correct

end LeanSpv.Verify.Gf2_64Clmul
