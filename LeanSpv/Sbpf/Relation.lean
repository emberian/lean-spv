import LeanSpv.Sbpf.Lower
import LeanSpv.Simt.Straight

/-!
# How a lane represents an sBPF state (`LeanSpv.Sbpf.Relation`)
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Simt

/-! ## Records -/

/-- Field `k` of a state, in the order of the record. -/
def SbpfState.field (s : SbpfState) (k : Nat) : BitVec 64 :=
  if h : k < 11 then s.regs ⟨k, h⟩
  else if k = cuField then s.cu
  else if k = statusField then s.status
  else s.mem (k - memField)

/-- Element of field `k` of lane `u` in workgroup `g`. -/
def slot (p : SbpfCfgProg) (g u k : Nat) : Nat := (g * p.fields + k) * 32 + u

/-- The elements of the record of lane `u` in workgroup `g`. -/
def owns (p : SbpfCfgProg) (g u : Nat) (i : Nat) : Bool := i % 32 == u && i / 32 / p.fields == g

theorem fields_pos (p : SbpfCfgProg) : 0 < p.fields := by simp only [SbpfCfgProg.fields, memField]; omega

theorem owns_slot {p : SbpfCfgProg} {g u k : Nat} (hu : u < 32) (hk : k < p.fields) :
    owns p g u (slot p g u k) = true := by
  have h1 : slot p g u k % 32 = u := by simp only [slot]; omega
  have h2 : slot p g u k / 32 = g * p.fields + k := by simp only [slot]; omega
  have h3 : (g * p.fields + k) / p.fields = g := by
    rw [Nat.mul_comm, Nat.mul_add_div (fields_pos p), Nat.div_eq_of_lt hk, Nat.add_zero]
  simp [owns, h1, h2, h3]

theorem owns_iff {p : SbpfCfgProg} {g u i : Nat} (hu : u < 32) :
    owns p g u i = true ↔ ∃ k, k < p.fields ∧ i = slot p g u k := by
  constructor
  · intro h
    simp only [owns, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨i / 32 % p.fields, Nat.mod_lt _ (fields_pos p), ?_⟩
    have := Nat.div_add_mod (i / 32) p.fields
    rw [h.2, Nat.mul_comm] at this
    simp only [slot, this]; omega
  · rintro ⟨k, hk, rfl⟩; exact owns_slot hu hk

theorem slot_lt {p : SbpfCfgProg} {g u k : Nat} (hu : u < 32) (hk : k < p.fields) :
    slot p g u k < (g + 1) * p.fields * 32 := by
  have : (g + 1) * p.fields = g * p.fields + p.fields := Nat.succ_mul _ _
  simp only [slot]; omega

theorem slot_inj {p : SbpfCfgProg} {g u k k' : Nat} : slot p g u k = slot p g u k' ↔ k = k' := by
  simp only [slot]; omega

/-- Different lanes own different elements. -/
theorem owns_disjoint {p : SbpfCfgProg} {g : Nat} {u v i : Nat} (h : u ≠ v)
    (hi : owns p g u i = true) : owns p g v i = false := by
  simp only [owns, Bool.and_eq_true, beq_iff_eq] at hi
  have : ¬ i % 32 = v := fun e => h (hi.1.symm.trans e)
  simp [owns, this]

/-! ## Names -/

/-- Results numbered from `n` are fresh: above the constants and within 32 bits. -/
structure Fresh (x : Ctx) (n : Nat) : Prop where
  lo : 32 + x.pool.length ≤ n
  hi : n + stride ≤ 2 ^ 32

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (UInt32.ofNat a = UInt32.ofNat b) ↔ a = b := by
  rw [← UInt32.toNat_inj, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem tid_eq {n j k : Nat} (hj : j < 64) (hk : k < 64) : (tid n j = tid n k) = (j = k) := by
  rw [tid, tid, ← UInt32.toNat_inj, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
  apply propext; omega

theorem tid_toNat {x : Ctx} {n j : Nat} (hf : Fresh x n) (hj : j < 64) : (tid n j).toNat = n + j := by
  have := hf.hi
  simp only [stride] at this
  rw [tid, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- An id below `n` is not one of the results. -/
theorem old_ne {x : Ctx} {n j : Nat} (hf : Fresh x n) {r : Id} (hr : r.toNat < n) (hj : j < 64) :
    (r = tid n j) = False := by
  apply eq_false
  intro h
  have := tid_toNat hf hj
  rw [← h] at this; omega

theorem vid_lt {x : Ctx} {n k : Nat} (hf : Fresh x n) (hk : k < 13) : (vid k).toNat < n := by
  have := hf.lo
  rw [vid, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

theorem k_lt {x : Ctx} {n : Nat} (hf : Fresh x n) {c : Scalar} (hc : c ∈ x.pool) :
    (x.k c).toNat < n := by
  have h1 := hf.lo
  have h2 := hf.hi
  have h3 := List.idxOf_lt_length_of_mem hc
  rw [Ctx.k, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

theorem small_lt {x : Ctx} {n : Nat} (hf : Fresh x n) {r : Id} (hr : r.toNat < 32) : r.toNat < n := by
  have := hf.lo; omega

/-! ## The relation -/

/-- Registers hold the names; variables hold fields `0..12`; the record holds the memory window. -/
structure Base (x : Ctx) (g u : Nat) (s : SbpfState) (σ : LC) : Prop where
  ssbo  : σ.getS idSsbo = some (.ptr ⟨.storageBuffer, 0, 0, .u64⟩)
  base  : ∃ b : BitVec 32, σ.getS idBase = some (.u32 b) ∧ b.toNat = slot x.prog g u 0
  var   : ∀ k, k < 13 → σ.getS (vid k) = some (varPtr k)
  const : ∀ c ∈ x.pool, σ.getS (x.k c) = some c
  vals  : ∀ k, k < 13 → σ.vals[k]? = some (some (s.field k))
  len   : σ.vals.length = 13
  mem   : ∀ k, 13 ≤ k → k < x.prog.fields →
    σ.cells[slot x.prog g u k]? = some (some (s.field k))
  own   : ∀ k, k < x.prog.fields → ∃ v, σ.cells[slot x.prog g u k]? = some (some v)

theorem Base.bind {x : Ctx} {g u : Nat} {s : SbpfState} {σ : LC} (h : Base x g u s σ) {n j : Nat}
    (hf : Fresh x n) (hj : j < 64) (v : Scalar) : Base x g u s (σ.bind (tid n j) v) := by
  have ne : ∀ {r : Id}, r.toNat < n → (σ.bind (tid n j) v).getS r = σ.getS r := fun hr => by
    simp only [LC.getS_bind, old_ne hf hr hj, ite_false]
  obtain ⟨h1, ⟨b, h2, h2'⟩, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ⟨b, ?_, h2'⟩, fun k hk => ?_, fun c hc => ?_, h5, h6, h7, h8⟩
  · rw [ne (small_lt hf (by decide)), h1]
  · rw [ne (small_lt hf (by decide)), h2]
  · rw [ne (vid_lt hf hk), h3 k hk]
  · rw [ne (k_lt hf hc), h4 c hc]

/-- Writing variable `k` changes field `k`. -/
theorem Base.setVal {x : Ctx} {g u : Nat} {s s' : SbpfState} {σ : LC} (h : Base x g u s σ) {k : Nat}
    (hk : k < 13) {v : BitVec 64} (hv : s'.field k = v)
    (hs : ∀ j, j ≠ k → s'.field j = s.field j) : Base x g u s' (σ.setVal k v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, fun j hj => ?_, by simp [h6], fun j hj hj' => ?_, h8⟩
  · by_cases hjk : j = k
    · subst hjk; simp [h6, hj, hv]
    · rw [LC.vals_setVal, List.getElem?_set_ne (Ne.symm hjk), h5 j hj, hs j hjk]
  · rw [LC.cells_setVal, h7 j hj hj', hs j (by omega)]

/-- Writing element `k` of the record: a word of the window, or field 0 with any value. -/
theorem Base.setCell {x : Ctx} {g u : Nat} {s s' : SbpfState} {σ : LC} (h : Base x g u s σ) {k : Nat}
    (hk : k < x.prog.fields) {v : BitVec 64} (hv : 13 ≤ k → s'.field k = v)
    (hs : ∀ j, j ≠ k ∨ j < 13 → s'.field j = s.field j) :
    Base x g u s' (σ.setCell (slot x.prog g u k) v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hlt : slot x.prog g u k < σ.cells.length := by
    obtain ⟨w, hw⟩ := h8 k hk; exact (List.getElem?_eq_some_iff.mp hw).1
  refine ⟨h1, h2, h3, h4, fun j hj => ?_, h6, fun j hj hj' => ?_, fun j hj => ?_⟩
  · rw [LC.vals_setCell, h5 j hj, hs j (.inr hj)]
  · by_cases hjk : j = k
    · subst hjk; simp [hlt, hv hj]
    · rw [LC.cells_setCell, List.getElem?_set_ne (fun e => hjk (slot_inj.mp e).symm), h7 j hj hj',
        hs j (.inl hjk)]
  · by_cases hjk : j = k
    · subst hjk; exact ⟨v, by simp [hlt]⟩
    · rw [LC.cells_setCell, List.getElem?_set_ne (fun e => hjk (slot_inj.mp e).symm)]; exact h8 j hj

/-- The lane represents `s`, and `live` holds whether `s` is running. -/
structure Rel (x : Ctx) (g u n : Nat) (live : Id) (s : SbpfState) (σ : LC) : Prop where
  toBase : Base x g u s σ
  old    : live.toNat < n
  live   : σ.getS live = some (.bool (decide (s.status = 0)))

/-! ## Fields of updated states -/

theorem field_setReg (s : SbpfState) (d : SbpfReg) (v : BitVec 64) (k : Nat) :
    (s.setReg d v).field k = if k = d.val then v else s.field k := by
  unfold SbpfState.field SbpfState.setReg
  by_cases h : k < 11
  · simp only [h, dite_true, Fin.ext_iff]
  · have : k ≠ d.val := by omega
    simp [h, this]

theorem field_status (s : SbpfState) (v : BitVec 64) (k : Nat) :
    ({ s with status := v } : SbpfState).field k = if k = statusField then v else s.field k := by
  unfold SbpfState.field
  by_cases h : k = statusField
  · subst h; simp [statusField, cuField]
  · simp [h]

theorem field_cu (s : SbpfState) (v : BitVec 64) (k : Nat) :
    ({ s with cu := v } : SbpfState).field k = if k = cuField then v else s.field k := by
  unfold SbpfState.field
  by_cases h : k = cuField
  · subst h; simp [cuField]
  · simp [h]

theorem field_setMem (s : SbpfState) (w : Nat) (v : BitVec 64) (k : Nat) :
    (s.setMem w v).field k = if k = memField + w then v else s.field k := by
  unfold SbpfState.field SbpfState.setMem
  simp only [cuField, statusField, memField]
  by_cases h : k < 11
  · have : k ≠ 13 + w := by omega
    simp [h, this]
  · by_cases h1 : k = 11
    · subst h1; simp; omega
    · by_cases h2 : k = 12
      · subst h2; simp; omega
      · have : (k - 13 = w) ↔ k = 13 + w := by omega
        simp [h, h1, h2, this]

theorem field_mem (s : SbpfState) (w : Nat) : s.field (memField + w) = s.mem w := by
  unfold SbpfState.field
  have h1 : ¬ memField + w < 11 := by simp only [memField]; omega
  have h2 : ¬ memField + w = cuField := by simp only [memField, cuField]; omega
  have h3 : ¬ memField + w = statusField := by simp only [memField, statusField]; omega
  simp [h1, h2, h3]

theorem field_reg (s : SbpfState) (d : SbpfReg) : s.field d.val = s.regs d := by
  simp [SbpfState.field]

@[simp] theorem field_cuField (s : SbpfState) : s.field cuField = s.cu := by
  simp [SbpfState.field, cuField]

@[simp] theorem field_statusField (s : SbpfState) : s.field statusField = s.status := by
  simp [SbpfState.field, cuField, statusField]

end LeanSpv.Sbpf
