import LeanSpv.Verify.Inhabited
import LeanSpv.Verify.Blake3CompressLanes

/-!
# BLAKE3 on the GPU (`LeanSpv.Verify.Blake3Compress`)

`tests/shaders/blake3_compress.comp`, compiled by `glslc -O`: 32 invocations compress one block each, with the round
macros of the LtHash shader, copied verbatim. The macros are `do … while (false)` loops, so the binary has 134 blocks:
seven loops for the rounds, with eight loops for the quarter-rounds in each.

* `binary`: the words of the `.spv` file decode, validate and lift to `entry`;
* `sound`: no undefined behaviour and no data race, in any execution, under any subgroup model;
* `correct`: the host reads the 16 words of `Blake3.compress`.
-/

namespace LeanSpv.Verify.Blake3Compress

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift LeanSpv.Verify.Blake3

variable {x : Fin 896 → UInt32}

/-! ## The dispatch is certified -/

def inv (t : Fin 32) : Inv (dispatch x) := ⟨(0 : Fin 1), (0 : Fin 1), t⟩

theorem inv_eq (a : Inv (dispatch x)) : a = inv a.t := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : g = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem start_eq (t : Fin 32) : ((dispatch x).start 0 0).core.threads t = lane₀ t := rfl

theorem start_lane (a : Inv (dispatch x)) : ((dispatch x).start a.w a.g).core.threads a.t = lane₀ a.t.val := by
  rw [inv_eq a]; exact start_eq a.t

/-- Lane `n / 16` may write word `n` of the output. -/
def ownership (x : Fin 896 → UInt32) : Ownership (dispatch x) where
  grain _ _ := 4
  owner l _ := if l.binding = 1 then some (inv ⟨l.byteAddr / 64 % 32, by omega⟩) else none

theorem allowed_table (t : Fin 32) (o : Nat → Oracle) (ws : Words) :
    (ownership x).allowsAll (inv t) (loads t o ++ stores t ws) = true :=
  of_table (f := fun t : Fin 32 => (ownership x).allowsAll (inv t) (loads t o ++ stores t ws)) (g := fun _ => true)
    (by kernel_rfl) t

theorem lanes_meet (x : Fin 896 → UInt32) : Meets (n := 32) ((dispatch x).env 0 0) prog mem₀
    (fun _ => dec) ((dispatch x).start 0 0).core.threads (fun p _ => visits [] p) :=
  .of_rows_barriers (K := fun _ => 1653) (rows := fun _ => []) (by decide +kernel)
    (fun t o => ⟨_, by rw [start_eq]; exact lane_run t.isLt o⟩) (by kernel_rfl)

theorem certified (x : Fin 896 → UInt32) : Certified (dispatch x) mem₀ (fun _ => dec) (fun _ _ p _ => visits [] p) (ownership x) where
  extent := extent x
  barriers := by show fullBarriers prog = true; decide +kernel
  meets w g := by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : g = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact lanes_meet x
  owned a o K r hr hf := by
    rw [start_lane] at hr
    rw [rows_run (lane_run a.t.isLt o) hr hf]
    apply Ownership.ok_of_allowsAll
    rw [inv_eq a]
    exact allowed_table a.t o _

/-- **No undefined behaviour, no data race**, in any execution under any subgroup model. -/
theorem sound (x : Fin 896 → UInt32) :
    (∀ pol (w g : Fin 1), Safe pol ((dispatch x).env w g) prog ((dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}, VulkanDispatchExec pol (dispatch x) R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex :=
  have h := kernel_sound binary rfl (certified x)
  ⟨h.2.1, fun he => ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-! ## The hash -/

/-- Word `n` of the input of invocation `t`: chaining value, block, counter, block length, flags. -/
def field (x : Fin 896 → UInt32) (t : Fin 32) (n : Nat) : BitVec 32 :=
  if h : 28 * t.val + n < 896 then (x ⟨28 * t.val + n, h⟩).toBitVec else 0

def cvIn (x : Fin 896 → UInt32) (t : Fin 32) : Words := (List.range 8).map (field x t)
def blockIn (x : Fin 896 → UInt32) (t : Fin 32) : Words := (List.range 16).map fun k => field x t (8 + k)

theorem writes_table (t : Fin 32) (o : Nat → Oracle) (ws : Words) : writesAt (loads t o ++ stores t ws) =
    (List.range 8).flatMap fun k => [(28 + 2 * k, outAt (16 * t + k)), (29 + 2 * k, outAt (16 * t + (8 + k)))] :=
  of_table (f := fun t : Fin 32 => writesAt (loads t o ++ stores t ws)) (g := fun t => (List.range 8).flatMap fun k =>
    [(28 + 2 * k, outAt (16 * t + k)), (29 + 2 * k, outAt (16 * t + (8 + k)))]) (by kernel_rfl) t

/-- Every word is written once. -/
theorem writer {t : Fin 32} {o : Nat → Oracle} {p : Nat} {e : LaneEvent} {l : MemLoc} {w : Nat} {v : UInt64}
    (h : (evs t o)[p]? = some e) (hw : writeOf e.kind = some (l, w, v)) :
    ∃ k, k < 8 ∧ ((p = 28 + 2 * k ∧ l = outAt (16 * t + k)) ∨ (p = 29 + 2 * k ∧ l = outAt (16 * t + (8 + k)))) := by
  have hm := mem_writesAt h hw
  rw [evs, writes_table] at hm
  simpa using hm

theorem outAt_inj {n m : Nat} (h : outAt n = outAt m) : n = m := by
  simp only [outAt, MemLoc.mk.injEq, true_and] at h; omega

theorem get_load {n : Nat} (hn : n < 28) (t : Nat) (o : Nat → Oracle) :
    (evs t o)[n]? = some (readBuf (inAt (28 * t + n)) (loadedWord (o (9 + 3 * n)))) := by
  rw [evs, List.getElem?_append_left (by simpa [loads] using hn)]
  simp [loads, hn]

/-- Position of word `n` of the output among the events. -/
def outPos (n : Nat) : Nat := if n < 8 then 28 + 2 * n else 29 + 2 * (n - 8)

theorem get_store {n : Nat} (hn : n < 16) (t : Nat) (o : Nat → Oracle) :
    (evs t o)[outPos n]? = some (writeBuf (outAt (16 * t + n)) (Verify.word (Blake3.word (output o) n))) := by
  unfold evs
  generalize output o = ws
  exact of_table (f := fun n : Fin 16 => (loads t o ++ stores t ws)[outPos n]?)
    (g := fun n => some (writeBuf (outAt (16 * t + n)) (Verify.word (Blake3.word ws n)))) (by kernel_rfl) ⟨n, hn⟩

theorem input_cell (n : Nat) (hn : n < 896) : (inAt n, 4, some (Verify.word (x ⟨n, hn⟩).toBitVec)) ∈ (dispatch x).cells := by
  have h := mem_cells (D := dispatch x) (sc := .storageBuffer) (bi := 0) (i := n)
    (cs := List.ofFn fun i => some ((x i).toBitVec.setWidth 64)) (c := some ((x ⟨n, hn⟩).toBitVec.setWidth 64))
    (List.mem_cons_self ..) rfl (fun v hv => by
      simp only [List.mem_ofFn, Option.some.injEq] at hv
      obtain ⟨i, rfl⟩ := hv
      exact ElemTy.trunc_u32 _) (by simp only [List.getElem?_ofFn, hn, dite_true])
  rw [inAt, Nat.mul_comm]
  exact h

theorem output_cell (n : Nat) (hn : n < 512) : ∃ c, (outAt n, 4, c) ∈ (dispatch x).cells := by
  have h := mem_cells (D := dispatch x) (sc := .storageBuffer) (bi := 1) (i := n)
    (cs := List.replicate 512 (some 0)) (c := some 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl (fun v hv => by
      simp only [List.mem_replicate, Option.some.injEq] at hv
      rw [hv.2]; rfl) (by simp only [List.getElem?_replicate, hn, ite_true])
  rw [outAt, Nat.mul_comm]
  exact ⟨_, h⟩

theorem hostGrain : (ownership x).HostGrain := fun _ _ _ => rfl

theorem extent_distinct (x : Fin 896 → UInt32) : Distinct (dispatch x) := by
  show ([(StorageClass.storageBuffer, 0), (.storageBuffer, 1)] : List (StorageClass × Nat)).Nodup
  decide

/-- **Every consistent execution computes BLAKE3**, under every subgroup model: the host reads the 16 words that the
reference compression function gives for the input of invocation `t`. -/
theorem correct {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch x) R ex) (t : Fin 32) (n : Fin 16) :
    R.out (outAt (16 * t + n)) = Verify.word (Blake3.word
      (compress (cvIn x t) (blockIn x t) (field x t 24) (field x t 25) (field x t 26) (field x t 27)) n) := by
  have C := certified x
  have hb := C.barriers
  have ho := C.owned_runs he
  obtain ⟨o, h1, -⟩ := C.runs he
  have ev : ∀ a, events R a = evs a.t (o a) := by
    intro a
    obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    rw [start_lane] at hr
    rw [← hev]; exact rows_run (lane_run a.t.isLt (o a)) hr hf
  have hin : ∀ k, k < 28 → input (o (inv t)) k = field x t k := by
    intro k hk
    have hlt : 28 * t.val + k < 896 := by omega
    rw [field, dite_eq_left hlt]
    refine loaded_of (read_host he hb ho hostGrain (extent_distinct x) (a := inv t) (p := k) (l := inAt (28 * t + k)) (w := 4)
      (e := readBuf _ (loadedWord (o (inv t) (9 + 3 * k)))) (by rw [ev]; exact get_load hk t _) rfl (input_cell _ hlt) ?_)
    intro c r g w' u' hg hw
    rw [ev] at hg
    obtain ⟨k, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := writer hg hw <;> simp [inAt, outAt] at h
  have hout : output (o (inv t)) =
      compress (cvIn x t) (blockIn x t) (field x t 24) (field x t 25) (field x t 26) (field x t 27) := by
    have e1 : cvOf (o (inv t)) = cvIn x t :=
      List.map_congr_left fun k hk => hin k (by have := List.mem_range.mp hk; omega)
    have e2 : blockOf (o (inv t)) = blockIn x t :=
      List.map_congr_left fun k hk => hin (8 + k) (by have := List.mem_range.mp hk; omega)
    rw [output, e1, e2, hin 24 (by omega), hin 25 (by omega), hin 26 (by omega), hin 27 (by omega)]
  have hn := n.isLt
  obtain ⟨c, hc⟩ := output_cell (x := x) (16 * t + n) (by omega)
  rw [← hout]
  refine host_reads he hb ho hostGrain (b := inv t) (q := outPos n) (l := outAt (16 * t + n)) (w := 4)
    (by rw [ev]; exact get_store hn t _) rfl hc ?_
  intro d r g w' u' hg hw
  rw [ev] at hg
  obtain ⟨k, hk, h⟩ := writer hg hw
  have key : d.t.val = t.val ∧ r ≤ outPos n := by
    unfold outPos
    rcases h with ⟨h3, h⟩ | ⟨h3, h⟩ <;> have h := outAt_inj h <;> split <;> omega
  exact ⟨by rw [inv_eq d, Fin.ext key.1], key.2⟩

/-! ## Executions exist -/

theorem scheduled (x : Fin 896 → UInt32) : Scheduled (dispatch x) mem₀ (fun _ => dec) (fun _ => []) where
  steady := .of_prog (by show steady prog = true; decide +kernel)
  buffers := rfl
  distinct := extent_distinct x
  barriers a o K es l h := by
    rw [start_lane] at h
    exact barriers_of_rows (lane_run a.t.isLt o) h

/-- **The dispatch has an execution**, for all inputs and under every subgroup model. -/
theorem inhabited (x : Fin 896 → UInt32) (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol (dispatch x) R ex :=
  (certified x).inhabited (scheduled x) pol

#leanspv_verify_axioms inhabited
#leanspv_verify_axioms sound
#leanspv_verify_axioms correct

end LeanSpv.Verify.Blake3Compress
