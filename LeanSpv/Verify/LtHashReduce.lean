import LeanSpv.Verify.Inhabited
import LeanSpv.Verify.LtHashReduceRun0
import LeanSpv.Verify.LtHashReduceRun1
import LeanSpv.Verify.LtHashReduceRun2

/-!
# The accumulation of an LtHash across subgroups (`LeanSpv.Verify.LtHashReduce`)

`tests/shaders/lthash_reduce.comp`, compiled by `glslc -O`: 128 invocations in four subgroups of 32 hold four
partial hashes of 128 words, 4 words per lane. Subgroups 1 to 3 copy theirs to shared memory; after `barrier()`
subgroup 0 adds all four as 256 independent 16-bit integers, two to a word, with carries kept apart by masks.

* `binary`: the words of the `.spv` file decode, validate and lift to `entry`;
* `sound`: no undefined behaviour and no data race, in any execution, under any subgroup model;
* `correct`: every 16-bit element of the hash the host reads is the sum of the four partial ones modulo `2^16`.
-/

namespace LeanSpv.Verify.LtHashReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-- **The symbolic run of every lane**, whatever its loads return. -/
theorem lane_run (g : Fin 4) (t : Fin 32) : Runs g t := by
  have ht := t.isLt
  match g with
  | 0 => exact if h : t.val < 16 then run_0_low (Nat.zero_le _) h else run_0_high (Nat.le_of_not_lt h) ht
  | 1 => exact run_1 (Nat.zero_le _) ht
  | 2 => exact run_2 (Nat.zero_le _) ht
  | 3 => exact run_3 (Nat.zero_le _) ht

/-! ## The dispatch is certified -/

variable {x : Fin 512 → UInt32}

def inv (g : Fin 4) (t : Fin 32) : Inv (dispatch x) := ⟨(0 : Fin 1), g, t⟩

theorem inv_eq (a : Inv (dispatch x)) : a = inv a.g a.t := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem start_eq (x : Fin 512 → UInt32) (g : Fin 4) (t : Fin 32) :
    ((dispatch x).start 0 g.val).core.threads t = lane₀ g t := rfl

theorem start_lane (a : Inv (dispatch x)) : ((dispatch x).start a.w a.g).core.threads a.t = lane₀ a.g a.t := by
  obtain ⟨w, g, t⟩ := a
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- Who may write a word: before the barrier lane `n / 4 % 32` of subgroup `n / 128 + 1` word `n` of the shared copy, and
in the whole dispatch lane `n / 4` of subgroup 0 word `n` of the hash. -/
def ownership (x : Fin 512 → UInt32) : Ownership (dispatch x) where
  grain _ _ := 4
  owner l z :=
    let n := l.byteAddr / 4
    if l.storageClass = .workgroup then
      if z = (0, 0) then some (inv ⟨n / 128 % 3 + 1, by omega⟩ ⟨n / 4 % 32, by omega⟩) else none
    else if l.binding = 1 then some (inv 0 ⟨n / 4 % 32, by omega⟩) else none

/-- A position in the rounds of a lane. -/
theorem get_round {α : Type} {f : Nat → List α} {m : Nat} (hf : ∀ w, (f w).length = m) (hm : 0 < m) :
    ∀ {n p : Nat} {e : α}, ((List.range n).flatMap f)[p]? = some e →
      p / m < n ∧ (f (p / m))[p % m]? = some e
  | 0, p, e, h => by simp at h
  | n + 1, p, e, h => by
    have hl : ((List.range n).flatMap f).length = m * n := by
      rw [List.length_flatMap]
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    rcases Nat.lt_or_ge p (m * n) with hp | hp
    · rw [List.getElem?_append_left (by omega)] at h
      obtain ⟨h1, h2⟩ := get_round hf hm h
      exact ⟨by omega, h2⟩
    · rw [List.getElem?_append_right (by omega), hl] at h
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      rw [hf] at hlt
      have e1 : p / m = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hp) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
      have e2 : p % m = p - m * n := by have := Nat.div_add_mod p m; rw [e1] at this; omega
      exact ⟨by omega, by rw [e1, e2]; exact h⟩

/-- Where a round is. -/
theorem round_get {α : Type} {f : Nat → List α} {m : Nat} (hf : ∀ w, (f w).length = m) {j : Nat} :
    ∀ {n w : Nat}, w < n → j < m → ((List.range n).flatMap f)[m * w + j]? = (f w)[j]?
  | 0, w, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h, hj => by
    have hl : ∀ n, ((List.range n).flatMap f).length = m * n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge w n with hw | hw
    · have : m * w + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hw
      rw [List.getElem?_append_left (by rw [hl]; omega)]
      exact round_get hf hw hj
    · obtain rfl : w = n := by omega
      rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      congr 1; omega

theorem copy_length (g t : Nat) (o : Nat → Oracle) :
    ((List.range 4).flatMap fun w => copyRound g t w o).length = 8 := rfl

/-- The events of a subgroup `g > 0`, … -/
theorem copy_cases {g t p : Nat} {o : Nat → Oracle} {e : LaneEvent} (hg : g ≠ 0) (h : (evs g t o)[p]? = some e) :
    (∃ w, w < 4 ∧ p < 8 ∧ ((p = 2 * w ∧ e = readBuf (inAt (128 * g + (4 * t + w))) (loadedWord (o (23 + 15 * w)))) ∨
      p = 2 * w + 1 ∧ e = writeLds (ldsAt (128 * (g - 1) + (4 * t + w))) (word (loaded (o (23 + 15 * w)))))) ∨
    e = barrier := by
  simp only [evs, hg, ite_false] at h
  rcases Nat.lt_or_ge p 8 with hp | hp
  · rw [List.getElem?_append_left (by rw [copy_length]; exact hp)] at h
    obtain ⟨h1, h2⟩ := get_round (m := 2) (fun _ => rfl) (by omega) h
    refine .inl ⟨p / 2, h1, hp, ?_⟩
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hm | hm <;> rw [hm] at h2 <;> cases h2
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr ⟨by omega, rfl⟩
  · rw [List.getElem?_append_right (by rw [copy_length]; exact hp)] at h
    have := List.mem_of_getElem? h
    simp only [List.mem_singleton] at this
    exact .inr this

/-- … and those of subgroup 0. -/
theorem add_cases {t p : Nat} {o : Nat → Oracle} {e : LaneEvent} (h : (evs 0 t o)[p]? = some e) :
    e = barrier ∨ ∃ w j, w < 4 ∧ j < 5 ∧ p = 1 + (5 * w + j) ∧ (addRound t w o)[j]? = some e := by
  simp only [evs, ite_true] at h
  cases p with
  | zero => cases h; exact .inl rfl
  | succ p =>
    rw [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := get_round (m := 5) (fun _ => rfl) (by omega) h
    exact .inr ⟨p / 5, p % 5, h1, by omega, by omega, h2⟩

theorem epoch_copy {g t p : Nat} {o : Nat → Oracle} (hg : g ≠ 0) (hp : p ≤ 8) : epochOf (evs g t o) p = 0 := by
  have h0 : epochOf (evs g t o) 8 = 0 := by simp only [evs, hg, ite_false]; rfl
  have := epochOf_mono (evs g t o) hp
  omega

theorem epoch_add {t p : Nat} {o : Nat → Oracle} (hp : p ≤ 20) : epochOf (evs 0 t o) (1 + p) = 1 := by
  have h1 : epochOf (evs 0 t o) 1 = 1 := rfl
  have h2 : epochOf (evs 0 t o) 21 = 1 := rfl
  have := epochOf_mono (evs 0 t o) (p := 1) (q := 1 + p) (by omega)
  have := epochOf_mono (evs 0 t o) (p := 1 + p) (q := 21) (by omega)
  omega

theorem lanes_meet (x : Fin 512 → UInt32) (g : Fin 4) : Meets (n := 32) ((dispatch x).env 0 g.val) prog mem₀
    (fun _ => dec) ((dispatch x).start 0 g.val).core.threads (fun p _ => visits (rows g) p) :=
  .of_rows_barriers (K := fun _ => steps g) (rows := fun _ => rows g) (by decide)
    (fun t o => ⟨_, lane_run g t o⟩) (by match g with | 0 | 1 | 2 | 3 => kernel_rfl)

theorem inv_mk {g g' : Fin 4} {t t' : Fin 32} (h1 : g.val = g'.val) (h2 : t.val = t'.val) :
    (inv g t : Inv (dispatch x)) = inv g' t' := by rw [Fin.ext h1, Fin.ext h2]

/-- Each access is allowed by `ownership`. -/
theorem allowed (g : Fin 4) (t : Fin 32) (o : Nat → Oracle) (p : Nat) (e : LaneEvent) (h : (evs g t o)[p]? = some e) :
    (ownership x).Ok (inv g t) (epochOf (evs g t o) p) e := by
  have ht : t.val < 32 := t.isLt
  have hg4 : g.val < 4 := g.isLt
  have word4 : ∀ (sc : StorageClass) (b n : Nat), (ownership x).Word ⟨sc, b, 4 * n⟩ 4 :=
    fun _ _ n => ⟨by omega, rfl, ⟨n, rfl⟩⟩
  -- the owners, from the number of the word
  have lds0 : ∀ n, n < 384 → ∀ (g : Fin 4) (t : Fin 32), g.val = n / 128 + 1 → t.val = n / 4 % 32 →
      (ownership x).owner (ldsAt n) (zone (ldsAt n) 0 0) = some (inv g t) := by
    intro n hn g t h1 h2
    have e : 4 * n / 4 = n := by omega
    simp only [ownership, ldsAt, zone, ite_true, e]
    congr 1
    exact inv_mk (by simp only; omega) (by simp only; omega)
  have lds1 : ∀ n, (ownership x).owner (ldsAt n) (zone (ldsAt n) 0 1) = none := fun n => rfl
  have out : ∀ n s (t : Fin 32), n < 128 → t.val = n / 4 → (ownership x).owner (outAt n) (zone (outAt n) 0 s) = some (inv 0 t) := by
    intro n s t hn h2
    have e : 4 * n / 4 = n := by omega
    simp only [ownership, outAt, zone, reduceCtorEq, ite_false, ite_true, e]
    congr 1
    exact inv_mk rfl (by simp only; omega)
  have inp : ∀ n s, (ownership x).owner (inAt n) (zone (inAt n) 0 s) = none := fun _ _ => rfl
  have rb : ∀ n v s, (ownership x).Ok (inv g t) s (readBuf (inAt n) v) := fun n v s =>
    ⟨fun l w u hr => by cases hr; exact ⟨word4 _ _ _, fun h => (by cases h), .inl (inp n s)⟩, fun l w u hr => by cases hr⟩
  have bar : ∀ s, (ownership x).Ok (inv g t) s barrier := fun s =>
    ⟨fun l w u hr => (by cases hr), fun l w u hr => by cases hr⟩
  by_cases hg : g.val = 0
  · rw [hg] at h ⊢
    rcases add_cases h with rfl | ⟨w, j, hw, hj, rfl, he⟩
    · exact bar _
    · rw [epoch_add (by omega)]
      have rl : ∀ n v, (ownership x).Ok (inv g t) 1 (readLds (ldsAt n) v) := fun n v =>
        ⟨fun l w u hr => by cases hr; exact ⟨word4 _ _ _, fun _ => ⟨rfl, rfl, show MemSemMask.hasVis .makeVisible = true by decide⟩, .inl (lds1 n)⟩, fun l w u hr => by cases hr⟩
      match j, hj, he with
      | 0, _, he => cases he; exact rb _ _ _
      | 1, _, he | 2, _, he | 3, _, he => cases he; exact rl _ _
      | 4, _, he =>
        cases he
        refine ⟨fun l w u hr => (by cases hr), fun l w' u hr => ?_⟩
        cases hr
        refine ⟨word4 _ _ _, fun h => (by cases h), (out _ _ t (by omega) (by omega)).trans ?_⟩
        rw [inv_mk (g := 0) (g' := g) hg.symm rfl]
  · rcases copy_cases hg h with ⟨w, hw, hp, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | rfl
    · exact rb _ _ _
    · rw [epoch_copy hg (by omega)]
      refine ⟨fun l w u hr => (by cases hr), fun l w' u hr => ?_⟩
      cases hr
      exact ⟨word4 _ _ _, fun _ => ⟨rfl, rfl, show MemSemMask.hasAv .makeAvailable = true by decide⟩, lds0 _ (by omega) g t (by omega) (by omega)⟩
    · exact bar _

theorem certified (x : Fin 512 → UInt32) : Certified (dispatch x) mem₀ (fun _ => dec)
    (fun _ g p _ => visits (rows g) p) (ownership x) where
  extent := extent x
  barriers := by show fullBarriers prog = true; decide
  meets w g := by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact lanes_meet x g
  owned a o K r hr hf := by
    rw [inv_eq a] at hr ⊢
    rw [rows_run (lane_run a.g a.t o) hr hf]
    exact allowed a.g a.t o

/-- **No undefined behaviour, no data race**, in any execution under any subgroup model. -/
theorem sound (x : Fin 512 → UInt32) :
    (∀ pol (w : Fin 1) (g : Fin 4), Safe pol ((dispatch x).env w g) prog ((dispatch x).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}, VulkanDispatchExec pol (dispatch x) R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex :=
  have h := kernel_sound binary rfl (certified x)
  ⟨h.2.1, fun he => ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-! ## The arithmetic -/

/-- The 16-bit integers in a word. -/
def low (a : BitVec 32) : BitVec 16 := a.setWidth 16
def high (a : BitVec 32) : BitVec 16 := (a >>> 16).setWidth 16

/-- **The masked addition adds the halves independently.** -/
theorem swar_halves (a b : BitVec 32) : low (swar a b) = low a + low b ∧ high (swar a b) = high a + high b := by
  have nat : ∀ h l : BitVec 16, (h ++ l).toNat = h.toNat * 65536 + l.toNat := by
    intro h l
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt l.isLt, Nat.shiftLeft_eq]
  have hi : ∀ a : BitVec 32, (high a).toNat = a.toNat / 65536 := by
    intro a
    have := a.isLt
    simp only [high, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have lo : ∀ a : BitVec 32, (low a).toNat = a.toNat % 65536 := fun a => BitVec.toNat_setWidth ..
  have split : ∀ a : BitVec 32, a = high a ++ low a := by
    intro a
    apply BitVec.eq_of_toNat_eq
    rw [nat, hi, lo]; omega
  have join : ∀ h l : BitVec 16, high (h ++ l) = h ∧ low (h ++ l) = l := by
    intro h l
    have := l.isLt
    exact ⟨BitVec.eq_of_toNat_eq (by rw [hi, nat]; omega), BitVec.eq_of_toNat_eq (by rw [lo, nat]; omega)⟩
  have m1 : ∀ a : BitVec 32, a &&& 4294901760#32 = high a ++ 0#16 := by
    intro a
    conv => lhs; rw [split a, show (4294901760#32) = BitVec.allOnes 16 ++ 0#16 by decide]
    rw [BitVec.and_append, BitVec.and_allOnes, BitVec.and_zero]
  have m2 : ∀ a : BitVec 32, a &&& 65535#32 = 0#16 ++ low a := by
    intro a
    conv => lhs; rw [split a, show (65535#32) = 0#16 ++ BitVec.allOnes 16 by decide]
    rw [BitVec.and_append, BitVec.and_allOnes, BitVec.and_zero]
  have e1 : (high a ++ 0#16) + (high b ++ 0#16) = (high a + high b) ++ 0#16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, nat, nat, nat, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have e2 : low (a + b) = low a + low b := BitVec.setWidth_add a b (by omega)
  have : swar a b = (high a + high b) ++ (low a + low b) := by
    rw [swar, m1, m1, m2, e1, e2, BitVec.or_append]
    simp
  rw [this]
  exact ⟨(join _ _).2, (join _ _).1⟩

/-! ## The hash -/

/-- Word `n` of partial hash `g`. -/
def partialHash (x : Fin 512 → UInt32) (g : Fin 4) (n : Fin 128) : BitVec 32 :=
  (x ⟨128 * g.val + n.val, by omega⟩).toBitVec

theorem input_cell (n : Nat) (hn : n < 512) : (inAt n, 4, some (word (x ⟨n, hn⟩).toBitVec)) ∈ (dispatch x).cells := by
  have h := mem_cells (D := dispatch x) (sc := .storageBuffer) (bi := 0) (i := n)
    (cs := List.ofFn fun i => some ((x i).toBitVec.setWidth 64)) (c := some ((x ⟨n, hn⟩).toBitVec.setWidth 64))
    (List.mem_cons_self ..) rfl (fun v hv => by
      simp only [List.mem_ofFn, Option.some.injEq] at hv
      obtain ⟨i, rfl⟩ := hv
      exact ElemTy.trunc_u32 _) (by simp only [List.getElem?_ofFn, hn, dite_true])
  rw [inAt, Nat.mul_comm]
  exact h

theorem output_cell (n : Nat) (hn : n < 128) : ∃ c, (outAt n, 4, c) ∈ (dispatch x).cells := by
  have h := mem_cells (D := dispatch x) (sc := .storageBuffer) (bi := 1) (i := n)
    (cs := List.replicate 128 (some 0)) (c := some 0)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl (fun v hv => by
      simp only [List.mem_replicate, Option.some.injEq] at hv
      rw [hv.2]; rfl) (by simp only [List.getElem?_replicate, hn, ite_true])
  rw [outAt, Nat.mul_comm]
  exact ⟨_, h⟩

theorem hostGrain : (ownership x).HostGrain := fun _ _ _ => rfl

theorem extent_distinct (x : Fin 512 → UInt32) : Distinct (dispatch x) := by
  show ([(StorageClass.storageBuffer, 0), (.workgroup, 63), (.storageBuffer, 1)] : List (StorageClass × Nat)).Nodup
  decide

/-- Every word is written once. -/
theorem writer {g t p : Nat} {o : Nat → Oracle} {e : LaneEvent} {l : MemLoc} {k : Nat} {v : UInt64}
    (h : (evs g t o)[p]? = some e) (hw : writeOf e.kind = some (l, k, v)) :
    (g ≠ 0 ∧ ∃ w, w < 4 ∧ p = 2 * w + 1 ∧ l = ldsAt (128 * (g - 1) + (4 * t + w))) ∨
    (g = 0 ∧ ∃ w, w < 4 ∧ p = 5 + 5 * w ∧ l = outAt (4 * t + w)) := by
  by_cases hg : g = 0
  · subst hg
    rcases add_cases h with rfl | ⟨w, j, hw', hj, rfl, he⟩
    · cases hw
    · match j, hj, he with
      | 0, _, he | 1, _, he | 2, _, he | 3, _, he => cases he; cases hw
      | 4, _, he => cases he; cases hw; exact .inr ⟨rfl, w, hw', by omega, rfl⟩
  · rcases copy_cases hg h with ⟨w, hw', hp, ⟨-, rfl⟩ | ⟨hp', rfl⟩⟩ | rfl
    · cases hw
    · cases hw; exact .inl ⟨hg, w, hw', hp', rfl⟩
    · cases hw

theorem ldsAt_inj {n m : Nat} (h : ldsAt n = ldsAt m) : n = m := by
  simp only [ldsAt, MemLoc.mk.injEq, true_and] at h; omega
theorem outAt_inj {n m : Nat} (h : outAt n = outAt m) : n = m := by
  simp only [outAt, MemLoc.mk.injEq, true_and] at h; omega

theorem get_copy {g t w j : Nat} {o : Nat → Oracle} (hg : g ≠ 0) (hw : w < 4) (hj : j < 2) :
    (evs g t o)[2 * w + j]? = (copyRound g t w o)[j]? := by
  simp only [evs, hg, ite_false]
  rw [List.getElem?_append_left (by rw [copy_length]; omega)]
  exact round_get (m := 2) (f := fun w => copyRound g t w o) (fun _ => rfl) hw hj

theorem get_add {t w j : Nat} {o : Nat → Oracle} (hw : w < 4) (hj : j < 5) :
    (evs 0 t o)[1 + (5 * w + j)]? = (addRound t w o)[j]? := by
  simp only [evs, ite_true]
  rw [Nat.add_comm, List.getElem?_cons_succ]
  exact round_get (m := 5) (f := fun w => addRound t w o) (fun _ => rfl) hw hj

/-- **The word the host reads**, in every consistent execution under every subgroup model. -/
theorem output {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch x) R ex) (n : Fin 128) : R.out (outAt n) =
      word (swar (swar (swar (partialHash x 0 n) (partialHash x 1 n)) (partialHash x 2 n)) (partialHash x 3 n)) := by
  have C := certified x
  have hb := C.barriers
  have ho := C.owned_runs he
  obtain ⟨o, h1, -⟩ := C.runs he
  have ev : ∀ a, events R a = evs a.g a.t (o a) := by
    intro a
    obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    rw [← hev]
    rw [start_lane] at hr
    exact rows_run (lane_run a.g a.t (o a)) hr hf
  have hn := n.isLt
  let t : Fin 32 := ⟨n.val / 4, by omega⟩
  let w := n.val % 4
  have hw : w < 4 := Nat.mod_lt _ (by omega)
  have htw : 4 * t.val + w = n.val := Nat.div_add_mod n.val 4
  -- inputs
  have no_in : ∀ {m : Nat} (c : Inv (dispatch x)) (r : Nat) (f : LaneEvent) (w' : Nat) (u' : UInt64), (events R c)[r]? = some f →
      writeOf f.kind = some (inAt m, w', u') → False := by
    intro m c r f w' u' hf hw'
    rw [ev] at hf
    rcases writer hf hw' with ⟨-, _, -, -, h⟩ | ⟨-, _, -, -, h⟩ <;> simp [inAt, ldsAt, outAt] at h
  have copied : ∀ g : Fin 4, g.val ≠ 0 → loaded (o (inv g t) (23 + 15 * w)) = partialHash x g n := by
    intro g hg
    refine loaded_of (read_host he hb ho hostGrain (extent_distinct x) (a := inv g t) (p := 2 * w + 0)
      (l := inAt (128 * g.val + n.val)) (w := 4) (e := readBuf _ (loadedWord (o (inv g t) (23 + 15 * w)))) ?_ rfl
      (input_cell _ (by omega)) fun c r f w' u' hf hw' => (no_in c r f w' u' hf hw').elim)
    rw [ev, show (inv g t : Inv (dispatch x)).g = g from rfl, get_copy hg hw (by omega), ← htw]
    rfl
  have own : loaded (o (inv 0 t) (23 + 60 * w)) = partialHash x 0 n := by
    refine loaded_of (read_host he hb ho hostGrain (extent_distinct x) (a := inv 0 t) (p := 1 + (5 * w + 0))
      (l := inAt (128 * 0 + n.val)) (w := 4) (e := readBuf _ (loadedWord (o (inv 0 t) (23 + 60 * w)))) ?_ rfl
      (input_cell _ (by omega)) fun c r f w' u' hf hw' => (no_in c r f w' u' hf hw').elim)
    rw [ev, Nat.mul_zero, Nat.zero_add, ← htw]
    exact get_add hw (by omega)
  -- words of the other subgroups, across the barrier
  have handed : ∀ (g : Fin 4) (j k : Nat), g.val = j → 0 < j → k = 16 + 14 * j + 60 * w →
      (addRound t w (o (inv 0 t)))[j]? = some (readLds (ldsAt (128 * (j - 1) + n.val)) (loadedWord (o (inv 0 t) k))) →
      loaded (o (inv 0 t) k) = partialHash x g n := by
    intro g j k hg hj hk hget
    have hj4 : j < 4 := hg ▸ g.isLt
    have hg0 : g.val ≠ 0 := by omega
    rw [← copied g hg0]
    have hp : (events R (inv 0 t))[1 + (5 * w + j)]? = some (readLds (ldsAt (128 * (j - 1) + n.val)) (loadedWord (o (inv 0 t) k))) := by
      rw [ev]; exact (get_add hw (by omega)).trans hget
    have hq : (events R (inv g t))[2 * w + 1]? = some (writeLds (ldsAt (128 * (j - 1) + n.val))
        (word (loaded (o (inv g t) (23 + 15 * w))))) := by
      rw [ev, ← hg, ← htw]; exact get_copy hg0 hw (by omega)
    refine loaded_of (read_shader he hb ho hp hq rfl rfl rfl ?_ ?_)
    · rw [ev, ev]
      show epochOf (evs g.val t.val _) _ < epochOf (evs 0 t.val _) _
      rw [epoch_copy hg0 (by omega), epoch_add (by omega)]; omega
    · intro c r f w' u' hf hw' _
      rw [ev] at hf
      rcases writer hf hw' with ⟨hc, v, hv, rfl, h⟩ | ⟨-, _, -, -, h⟩
      · have h := ldsAt_inj h
        have c1 : c.g.val < 4 := c.g.isLt
        have c2 : c.t.val < 32 := c.t.isLt
        have htv : t.val = n.val / 4 := rfl
        have hwv : w = n.val % 4 := rfl
        refine .inl ⟨?_, by omega⟩
        rw [inv_eq c]
        exact inv_mk (g := c.g) (t := c.t) (by omega) (by omega)
      · simp [ldsAt, outAt] at h
  obtain ⟨c, hc⟩ := output_cell (x := x) n hn
  have hq : (events R (inv 0 t))[1 + (5 * w + 4)]? = some (writeBuf (outAt n)
      (word (swar (swar (swar (loaded (o (inv 0 t) (23 + 60 * w))) (loaded (o (inv 0 t) (30 + 60 * w))))
        (loaded (o (inv 0 t) (44 + 60 * w)))) (loaded (o (inv 0 t) (58 + 60 * w)))))) := by
    rw [ev, ← htw]; exact get_add hw (by omega)
  rw [host_reads he hb ho hostGrain hq rfl hc (by
    intro c r f w' u' hf hw'
    rw [ev] at hf
    rcases writer hf hw' with ⟨-, _, -, -, h⟩ | ⟨hc, v, hv, rfl, h⟩
    · simp [ldsAt, outAt] at h
    · have h := outAt_inj h
      have c2 : c.t.val < 32 := c.t.isLt
      have htv : t.val = n.val / 4 := rfl
      have hwv : w = n.val % 4 := rfl
      refine ⟨?_, by omega⟩
      rw [inv_eq c]
      exact inv_mk (g := c.g) (t := c.t) hc (by omega)), own,
    handed 1 1 _ rfl (by omega) (by omega)
      (by rw [← htw, Nat.sub_self, Nat.mul_zero, Nat.zero_add]; rfl),
    handed 2 2 _ rfl (by omega) (by omega) (by rw [← htw]; rfl),
    handed 3 3 _ rfl (by omega) (by omega) (by rw [← htw]; rfl)]

/-- **Every consistent execution adds up the four hashes**, as 256 integers modulo `2^16`: word `n` that the host reads
holds in each half the sum of that half of word `n` of the partial hashes. -/
theorem correct {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch x) R ex) (n : Fin 128) : ∃ v, R.out (outAt n) = word v ∧
      low v = low (partialHash x 0 n) + low (partialHash x 1 n) + low (partialHash x 2 n) + low (partialHash x 3 n) ∧
      high v = high (partialHash x 0 n) + high (partialHash x 1 n) + high (partialHash x 2 n) + high (partialHash x 3 n) :=
  ⟨_, output he n, by simp only [(swar_halves _ _).1], by simp only [(swar_halves _ _).2]⟩

/-! ## Executions exist -/

theorem scheduled (x : Fin 512 → UInt32) :
    Scheduled (dispatch x) mem₀ (fun _ => dec) (fun _ => [(.merge (.step (.entry prog.entry) 167) 188, 1)]) where
  steady := by show steady prog = true; decide +kernel
  shared := rfl
  distinct := extent_distinct x
  barriers a o K es l h := by
    rw [start_lane] at h
    refine (barriers_of_rows (lane_run a.g a.t o) h).trans ?_
    show ([(.merge (.step (.entry prog.entry) 167) 188, 1)].filter (wgPoint prog)) = [(.merge (.step (.entry prog.entry) 167) 188, 1)]
    decide +kernel

/-- **The dispatch has an execution**, for all inputs and under every subgroup model. -/
theorem inhabited (x : Fin 512 → UInt32) (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol (dispatch x) R ex :=
  (certified x).inhabited (scheduled x) pol

#leanspv_verify_axioms inhabited
#leanspv_verify_axioms sound
#leanspv_verify_axioms correct

end LeanSpv.Verify.LtHashReduce
