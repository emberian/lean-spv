import LeanSpv.Simt.FreeStraight
import LeanSpv.Sbpf.Soundness
import LeanSpv.Sbpf.Ssa

/-!
# A lane ends whatever it loads (`LeanSpv.Sbpf.FreeRun`)

In `MemMode.free` a load may return any value, so a word that a lane reads back need not be the one it stored.
`lane_ends`: a lane of a compiled program still runs to its end, without undefined behaviour and within its own
record. At each point it represents *some* sBPF state; a load changes the window of that state to agree with what was
loaded, which costs no compute units and restarts no stopped lane.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Cfg (Block Fn Term)
open LeanSpv.Simt LeanSpv.Vulkan

/-- The names of the lane's variables. -/
def IsVar (r : Id) : Prop := ∃ k, k < 14 ∧ r = vid k

section
variable {x : Ctx} {g u n : Nat} {s : SbpfState} {σ : LC} {q : Nat → Bool}

theorem Base.vars (h : Base x g u s σ) : Vars IsVar σ := by
  rintro r ⟨k, hk, rfl⟩; exact ⟨k, h.var k hk⟩

theorem tid_not_var (hf : Fresh x n) {j : Nat} (hj : j < 64) : ¬ IsVar (tid n j) := by
  rintro ⟨k, hk, e⟩
  exact of_eq_false (old_ne hf (vid_lt hf hk) hj) e.symm

theorem def_resultOf {i : Instr} {r : Id} (h : i.def? = some r) : resultOf i = some r := by
  unfold Instr.def? at h; split at h <;> first | exact h | cases h

/-- Code whose results are those of one group, and which loads from variables only. -/
theorem local_of (hf : Fresh x n) {is : List Instr} {js : List Nat} (h : results is = js.map (tid n)) (hj : ∀ j ∈ js, j < 64)
    (hl : ∀ r p a, Instr.load r p a ∈ is → IsVar p) : Local IsVar is := by
  intro i hi
  refine ⟨fun r p a e => hl r p a (e ▸ hi), fun r hr => ?_⟩
  have : r ∈ results is := List.mem_filterMap.mpr ⟨i, hi, def_resultOf hr⟩
  rw [h] at this
  obtain ⟨j, hj', rfl⟩ := List.mem_map.mp this
  exact tid_not_var hf (hj j hj')

/-- The state with another value in field `k`. -/
def SbpfState.withField (s : SbpfState) (k : Nat) (v : BitVec 64) : SbpfState where
  regs r := if r.val = k then v else s.regs r
  cu := if k = cuField then v else s.cu
  status := if k = statusField then v else s.status
  mem i := if memField + i = k then v else s.mem i

theorem withField_field (s : SbpfState) (k : Nat) (v : BitVec 64) (j : Nat) :
    (s.withField k v).field j = if j = k then v else s.field j := by
  unfold SbpfState.field SbpfState.withField
  simp only [cuField, statusField, memField]
  by_cases h1 : j < 12
  · simp [h1]
  · by_cases h2 : j = 12
    · subst h2; by_cases h : k = 12
      · subst h; simp
      · simp [h, Ne.symm h]
    · by_cases h3 : j = 13
      · subst h3; by_cases h : k = 13
        · subst h; simp
        · simp [h, Ne.symm h]
      · simp only [h1, h2, h3, dite_false, ite_false, show 14 + (j - 14) = j by omega]

/-! ## Instructions -/

/-- What an instruction, a body or a charge does not change, whatever is loaded: units are kept, and a stopped lane
stays stopped. -/
structure Keeps (s s' : SbpfState) : Prop where
  cu : s'.cu = s.cu
  stopped : s.status ≠ 0 → s'.status ≠ 0

theorem Keeps.trans {a b c : SbpfState} (h : Keeps a b) (h' : Keeps b c) : Keeps a c :=
  ⟨h'.cu.trans h.cu, fun h1 => h'.stopped (h.stopped h1)⟩

theorem stepInsn_keeps (p : SbpfCfgProg) (s : SbpfState) (i : SbpfInsn) : Sbpf.Keeps s (stepInsn p s i) :=
  ⟨stepInsn_cu p s i, fun h => by rw [stepInsn_stopped h]; exact h⟩

/-- All loads are from variables. -/
def LoadsVars (is : List Instr) : Prop := ∀ r p a, Instr.load r p a ∈ is → IsVar p

theorem loadsVars_nil : LoadsVars [] ↔ True := by simp [LoadsVars]
theorem loadsVars_cons {i : Instr} {is : List Instr} :
    LoadsVars (i :: is) ↔ (∀ r p a, i = .load r p a → IsVar p) ∧ LoadsVars is := by
  simp only [LoadsVars, List.mem_cons]
  exact ⟨fun h => ⟨fun r p a e => h r p a (.inl e.symm), fun r p a e => h r p a (.inr e)⟩,
    fun h r p a e => e.elim (fun e => h.1 r p a e.symm) (h.2 r p a)⟩
theorem loadsVars_append {is js : List Instr} : LoadsVars (is ++ js) ↔ LoadsVars is ∧ LoadsVars js := by
  simp only [LoadsVars, List.mem_append]
  exact ⟨fun h => ⟨fun r p a e => h r p a (.inl e), fun r p a e => h r p a (.inr e)⟩,
    fun h r p a e => e.elim (h.1 r p a) (h.2 r p a)⟩
theorem loadsVars_load {r p : Id} {a : Simt.Access} :
    (∀ r' p' a', Instr.load r p a = .load r' p' a' → IsVar p') ↔ IsVar p :=
  ⟨fun h => h _ _ _ rfl, fun h _ _ _ e => by cases e; exact h⟩
theorem isVar_reg (d : SbpfReg) : IsVar (vid d.val) := ⟨d.val, by omega, rfl⟩
theorem isVar_cu : IsVar (vid cuField) := ⟨_, by decide, rfl⟩
theorem isVar_status : IsVar (vid statusField) := ⟨_, by decide, rfl⟩

macro "loads_vars" : tactic => `(tactic|
  simp only [insnCode, srcCode, aluCode, coreCode, assign, stopIf, windowAddr, chargeCode, condCode, termCode,
    SbpfAluOp.divides, loadsVars_nil, loadsVars_cons, loadsVars_append, List.nil_append, List.append_nil, ite_true, ite_false,
    Bool.false_eq_true, loadsVars_load, reduceCtorEq, false_implies, implies_true, and_true, true_and, isVar_reg, isVar_cu,
    isVar_status, getCode, putCode, fieldAddr])

theorem src_loads (n : Nat) (src : SbpfSrc) : LoadsVars (srcCode n src) := by cases src <;> loads_vars

theorem stopIf_loads (x : Ctx) (n : Nat) (live bad : Id) (c : BitVec 64) : LoadsVars (stopIf x n live bad c) := by loads_vars

theorem pay_loads (x : Ctx) (n : Nat) (b : SbpfBlock) : LoadsVars (payCode x n b) := by
  unfold payCode; split
  · simp only [freeCode]; loads_vars
  · loads_vars

/-- Instructions that load from variables only. -/
def _root_.LeanSpv.Sbpf.SbpfInsn.plain : SbpfInsn → Bool
  | .load .. | .store .. | .spill .. | .fill .. => false
  | _ => true

theorem plain_loads (x : Ctx) (n : Nat) (live : Id) {i : SbpfInsn} (h : i.plain = true) : LoadsVars (insnCode x n live i) := by
  cases i with
  | alu w op d src => cases w <;> cases op <;> cases src <;> loads_vars
  | be w d =>
    have : ∀ m bytes, LoadsVars ((List.range m).flatMap (beStep x n bytes)) := by
      intro m bytes r p a h
      obtain ⟨k, -, h⟩ := List.mem_flatMap.mp h
      simp [beStep] at h
    simp only [insnCode, assign, loadsVars_append, this]; loads_vars
  | lddw d v => loads_vars
  | trap => loads_vars
  | _ => cases h

/-- **An access to the record**: it may load any value, and then goes on as if the record had held it. -/
theorem word_free (hf : Fresh x n) {live : Id} (h : Rel x g u n live s σ) {addr rest : List Instr}
    (hp : wp (owns x.prog g u) (addr ++ [.load (tid n 34) (tid n 33) {}]) (fun σ' => ∃ k, k < x.prog.fields ∧
      σ'.getS (tid n 33) = some (.ptr ⟨.storageBuffer, 0, 8 * slot x.prog g u k, .u64⟩)) σ)
    (ha : LoadsVars addr) (hns : ∀ i ∈ addr, ∀ p v a, i ≠ .store p v a) {js : List Nat}
    (hj : results (addr ++ .load (tid n 34) (tid n 33) {} :: rest) = js.map (tid n)) (hj' : ∀ j ∈ js, j < 64)
    (hl : LoadsVars rest) {P : LC → Prop}
    (hP : ∀ s' σ', Rel x g u n live s' σ' → Sbpf.Keeps s s' →
      wp (owns x.prog g u) (addr ++ .load (tid n 34) (tid n 33) {} :: rest) P σ') :
    wpF (owns x.prog g u) (addr ++ .load (tid n 34) (tid n 33) {} :: rest) P σ := by
  obtain ⟨σ₂, r2, k, hk, p2⟩ := wp_iff.mp hp
  obtain ⟨σ₁, r1, r3⟩ : ∃ σ₁, runL (owns x.prog g u) σ addr = some σ₁ ∧
      run1 (owns x.prog g u) σ₁ (.load (tid n 34) (tid n 33) {}) = some σ₂ := by
    have := (wp_iff (P := fun σ' => σ' = σ₂)).mpr ⟨σ₂, r2, rfl⟩
    rw [wp_append] at this
    obtain ⟨σ₁, h1, σ', h2, h3⟩ := wp_iff.mp this
    cases h3; exact ⟨σ₁, h1, h2⟩
  have p1 : σ₁.getS (tid n 33) = some (.ptr ⟨.storageBuffer, 0, 8 * slot x.prog g u k, .u64⟩) := by
    rw [← run1_regs r3 (r := tid n 33)]
    · exact p2
    · simp only [Instr.def?, ne_eq, Option.some.injEq, tid_eq, Nat.reduceLT, Nat.reduceEqDiff, not_false_eq_true]
  have hloc : ∀ {is : List Instr}, (∀ i ∈ is, i ∈ addr ++ .load (tid n 34) (tid n 33) {} :: rest) → LoadsVars is →
      Local IsVar is := by
    intro is hsub hlv i hi
    refine ⟨fun r p a e => hlv r p a (e ▸ hi), fun r hr => ?_⟩
    have : r ∈ results (addr ++ .load (tid n 34) (tid n 33) {} :: rest) :=
      List.mem_filterMap.mpr ⟨i, hsub i hi, def_resultOf hr⟩
    rw [hj] at this
    obtain ⟨j, hjm, rfl⟩ := List.mem_map.mp this
    exact tid_not_var hf (hj' j hjm)
  refine wpF_split h.toBase.vars (hloc (fun i hi => List.mem_append_left _ hi) ha) hns
    (tid_not_var hf (by decide)) (hloc (fun i hi => List.mem_append_right _ (List.mem_cons_of_mem _ hi)) hl) r1 p1 fun v => ?_
  refine hP (if k < 14 then s else s.withField k v) _ ⟨h.toBase.setCell hk ?_ ?_, h.old, ?_⟩ ?_
  · intro hk'; simp only [Nat.not_lt.mpr hk', ite_false, withField_field, ite_true]
  · intro j hjk
    split
    · rfl
    · rw [withField_field, ite_eq_right (by omega)]
  · rw [LC.getS_setCell, h.live]
    split
    · rfl
    · simp only [SbpfState.withField, statusField, show ¬ k = 13 by omega, ite_false]
  · split
    · exact ⟨rfl, id⟩
    · refine ⟨?_, ?_⟩ <;> simp only [SbpfState.withField, cuField, statusField, show ¬ k = 12 by omega, show ¬ k = 13 by omega, ite_false]
      exact id

/-- A checked access. -/
theorem window_free (hc : Consts x) (hf : Fresh x n) (hu : u < 32) (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32)
    {live : Id} (h : Rel x g u n live s σ) {w : SbpfSize} {b : SbpfReg} {off : BitVec 16} (hm : .u64 (windowOffset x.prog off) ∈ x.pool)
    (hm' : .u64 w.slack ∈ x.pool) {rest : List Instr} {js : List Nat} (hj : results (windowCode x n live w b off ++ rest) = js.map (tid n))
    (hj' : ∀ j ∈ js, j < 64) (hl : LoadsVars rest) {P : LC → Prop}
    (hP : ∀ s' σ', Rel x g u n live s' σ' → Sbpf.Keeps s s' → wp (owns x.prog g u) (windowCode x n live w b off ++ rest) P σ') :
    wpF (owns x.prog g u) (windowCode x n live w b off ++ rest) P σ := by
  have hw : windowCode x n live w b off ++ rest = windowAddr x n live w b off ++ .load (tid n 34) (tid n 33) {} :: rest := by
    simp only [windowCode, List.append_assoc, List.singleton_append]
  rw [hw] at hj ⊢
  refine word_free hf h ?_ (by loads_vars) (fun i hi p v a e => by subst e; simp [windowAddr] at hi) hj hj' hl
    fun s' σ' h1 h2 => hw ▸ hP s' σ' h1 h2
  exact window_sound hc hf hu hg h.toBase h.live h.old hm hm' fun σ' v _ _ _ _ _ h33 _ _ _ => ⟨_, selField_lt _ _ _ _, h33⟩

/-- An access to a field by its number. -/
theorem field_free (hf : Fresh x n) (hu : u < 32) (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32)
    {live : Id} (h : Rel x g u n live s σ) {k : Nat} (hk : k < x.prog.fields) (hk' : 14 ≤ k) (hm : fieldConst k ∈ x.pool)
    {rest : List Instr} {js : List Nat} (hj : results (fieldCode x n k ++ rest) = js.map (tid n)) (hj' : ∀ j ∈ js, j < 64)
    (hl : LoadsVars rest) {P : LC → Prop}
    (hP : ∀ s' σ', Rel x g u n live s' σ' → Sbpf.Keeps s s' → wp (owns x.prog g u) (fieldCode x n k ++ rest) P σ') :
    wpF (owns x.prog g u) (fieldCode x n k ++ rest) P σ := by
  have hw : fieldCode x n k ++ rest = fieldAddr x n k ++ .load (tid n 34) (tid n 33) {} :: rest := by
    simp only [fieldCode, List.append_assoc, List.singleton_append]
  rw [hw] at hj ⊢
  refine word_free hf h ?_ (by loads_vars) (fun i hi p v a e => by subst e; simp [fieldAddr] at hi) hj hj' hl
    fun s' σ' h1 h2 => hw ▸ hP s' σ' h1 h2
  exact fieldCode_sound hf hu hg h.toBase hk hk' hm fun σ' _ _ h33 _ => ⟨_, hk, h33⟩

theorem insn_free (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) {live : Id} (h : Rel x g u n live s σ) {i : SbpfInsn}
    (hm : ∀ c ∈ i.consts x.prog, c ∈ x.pool) :
    wpF (owns x.prog g u) (insnCode x n live i)
      (fun σ' => ∃ s', Rel x g u (n + stride) (liveAfter n live i) s' σ' ∧ Sbpf.Keeps s s') σ := by
  have run : ∀ s' σ', Rel x g u n live s' σ' → Sbpf.Keeps s s' → wp (owns x.prog g u) (insnCode x n live i)
      (fun σ' => ∃ s', Rel x g u (n + stride) (liveAfter n live i) s' σ' ∧ Sbpf.Keeps s s') σ' := fun s' σ' h' hk =>
    wp_mono (fun _ h2 => ⟨_, h2, hk.trans (stepInsn_keeps _ _ _)⟩) (insn_sound hc hf hu hg h' hm)
  have hs := insn_slots x n live i
  have easy : LoadsVars (insnCode x n live i) → wpF (owns x.prog g u) (insnCode x n live i)
      (fun σ' => ∃ s', Rel x g u (n + stride) (liveAfter n live i) s' σ' ∧ Sbpf.Keeps s s') σ := fun hl =>
    wpF_of_wp h.toBase.vars (local_of hf hs (slots_ok _ i).2 hl) (run s σ h ⟨rfl, id⟩)
  cases i with
  | alu | be | lddw | trap => exact easy (plain_loads x n live rfl)
  | load w d b off =>
    refine window_free hc hf hu hg h (hm _ (by simp [SbpfInsn.consts])) (hm _ (by simp [SbpfInsn.consts])) hs (slots_ok _ _).2 ?_ run
    simp only [loadsVars_append, stopIf_loads]; cases w <;> loads_vars
  | store w b off src =>
    refine window_free hc hf hu hg h (hm _ (by simp [SbpfInsn.consts])) (hm _ (by simp [SbpfInsn.consts])) hs (slots_ok _ _).2 ?_ run
    simp only [loadsVars_append, stopIf_loads, src_loads]; cases w <;> loads_vars
  | spill k r | fill d k =>
    by_cases hk : k < x.prog.spillWords
    · have hlt : x.prog.spillField k < x.prog.fields := by simp only [SbpfCfgProg.spillField, SbpfCfgProg.fields]; omega
      simp only [insnCode, hk, ite_true] at hs run ⊢
      exact field_free hf hu hg h hlt (Nat.le_add_right _ _) (hm _ (by simp [SbpfInsn.consts])) hs (slots_ok _ _).2
        (by loads_vars) run
    · exact easy (by simp only [insnCode, hk, ite_false, loadsVars_nil])

theorem body_free (hc : Consts x) (hu : u < 32) (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) :
    ∀ (is : List SbpfInsn) {n : Nat} {live : Id} {s : SbpfState} {σ : LC}, 32 + x.pool.length ≤ n →
      n + stride * is.length ≤ 2 ^ 32 → Rel x g u n live s σ →
      (∀ i ∈ is, ∀ c ∈ i.consts x.prog, c ∈ x.pool) →
      wpF (owns x.prog g u) (bodyCode x n live is)
        (fun σ' => ∃ s', Rel x g u (n + stride * is.length) (liveAtEnd n live is) s' σ' ∧ Sbpf.Keeps s s') σ
  | [], n, live, s, σ, _, _, h, _ => ⟨s, h, rfl, id⟩
  | i :: is, n, live, s, σ, h1, h2, h, hm => by
    have e : n + stride * (i :: is).length = n + stride + stride * is.length := by
      simp only [List.length_cons, Nat.mul_succ]; omega
    rw [bodyCode, wpF_append, e]
    refine wpF_mono (fun σ₁ ⟨s₁, h', k'⟩ => ?_) (insn_free hc ⟨h1, by omega⟩ hu hg h (hm i (by simp)))
    exact wpF_mono (fun σ₂ ⟨s₂, h2, k2⟩ => ⟨s₂, h2, k'.trans k2⟩)
      (body_free hc hu hg is (by omega) (by omega) h' fun j hj => hm j (by simp [hj]))

end

/-! ## Blocks -/

section
variable {p : SbpfCfgProg} {g u : Nat}

theorem charge_running {c : Nat} {s : SbpfState} (h : (charge c s).status = 0) :
    s.status = 0 ∧ (charge c s).cu.toNat + c = s.cu.toNat := by
  have hs : s.status = 0 := by
    refine Classical.byContradiction fun hs => ?_
    simp only [charge, ne_eq, hs, not_false_eq_true, ite_true] at h
  have hc : c ≤ s.cu.toNat := by
    refine Classical.byContradiction fun hc => ?_
    simp [charge, hs, Nat.lt_of_not_le hc, Status.outOfCu] at h
  have := s.cu.isLt
  refine ⟨hs, ?_⟩
  simp only [charge, hs, ne_eq, not_true_eq_false, ite_false, Nat.not_lt.mpr hc, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The state after a block whose loads returned anything: it has been paid for, or the lane has stopped. -/
def After (b : SbpfBlock) (s s' : SbpfState) : Prop :=
  s'.status = 0 → s.status = 0 ∧ s'.cu.toNat + b.cost = s.cu.toNat

theorem term_loads (x : Ctx) (n : Nat) (live : Id) (t : SbpfTerm) : LoadsVars (termCode x n live t) := by
  cases t with
  | exit =>
    intro r p a h
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
    simp only [copyOut, List.mem_cons, reduceCtorEq, Instr.load.injEq, List.not_mem_nil, or_false, false_or] at h
    obtain ⟨-, rfl, -⟩ := h
    exact ⟨k, by simpa [memField] using hk, rfl⟩
  | jmp t => loads_vars
  | br c d src t f =>
    simp only [termCode, loadsVars_append, src_loads]
    refine ⟨by loads_vars, trivial, by cases c <;> loads_vars, ?_⟩
    split <;> loads_vars

theorem main_free (hw : p.Runnable) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {b : SbpfBlock} (hb : b ∈ p.blocks) {n : Nat} (h1 : firstTemp p ≤ n) (h2 : n + b.idCount ≤ idBound p)
    {s : SbpfState} {σ : LC} (h : Base (ctx p) g u s σ) :
    wpF (owns p g u) (mainCode (ctx p) n b)
      (fun σ' => ∃ s', After b s s' ∧ AtTerm p g u (n + stride * (b.body.length + 2)) b.term s' σ') σ := by
  have hc := consts_ctx p
  have hid := hw.ids
  have hm := block_consts hb
  have h1' : 32 + (ctx p).pool.length ≤ n := h1
  simp only [SbpfBlock.idCount, stride] at h2 ⊢
  have hf1 : Fresh (ctx p) (n + stride) := ⟨by omega, by simp only [stride]; omega⟩
  rw [mainCode, List.append_assoc, wpF_append]
  refine wpF_mono (fun σ₁ r1 => ?_) (wpF_of_wp h.vars (local_of hf1 (pay_results _ _ _) (paySlots_ok b).2 (pay_loads _ _ _))
    (pay_sound (q := owns p g u) hc hf1 h (b := b) (hw.costs b hb) (hm _ (by simp [SbpfBlock.consts, SbpfBlock.costConst]))))
  rw [wpF_append]
  have r1' : Rel (ctx p) g u (n + 2 * stride) (tid (n + stride) 4) (charge b.cost s) σ₁ := by
    have : n + stride + stride = n + 2 * stride := by omega
    exact this ▸ r1
  refine wpF_mono (fun σ₂ ⟨s₂, r2, k2⟩ => ?_) (body_free hc hu hg b.body (by simp only [stride]; omega)
    (by simp only [stride]; omega) r1' fun i hi c hci => hm c (by
      simp only [SbpfBlock.consts, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact .inr (.inl ⟨i, hi, hci⟩)))
  have hn : n + 2 * stride + stride * b.body.length = n + 64 * (b.body.length + 2) := by
    simp only [stride]; omega
  rw [hn] at r2
  have hf2 : Fresh (ctx p) (n + 64 * (b.body.length + 2)) := ⟨by omega, by simp only [stride]; omega⟩
  have after : After b s s₂ := fun h0 => by
    have hq : (charge b.cost s).status = 0 := Classical.byContradiction fun hq => k2.stopped hq h0
    rw [k2.cu]; exact charge_running hq
  refine wpF_of_wp r2.toBase.vars (local_of hf2 (term_results _ _ _ _) (termSlots_ok _ _).2 (term_loads _ _ _ _)) ?_
  refine wp_mono (fun σ₃ h3 => ⟨s₂, after, h3⟩) ?_
  cases ht : b.term with
  | exit =>
    refine wp_mono (fun σ₃ ⟨b3, r3⟩ => ?_) (copyOut_sound hc hf2 hu hg r2.toBase 14 (Nat.le_refl _))
    intro k hk
    by_cases h14 : k < 14
    · exact r3 k h14
    · exact b3.mem k (by omega) hk
  | jmp t => exact r2.toBase
  | br c d src t f =>
    refine br_sound (q := owns p g u) hc hf2 r2 fun k hk => hm k ?_
    simp only [SbpfBlock.consts, List.mem_cons, List.mem_append, ht, SbpfTerm.consts]
    exact .inr (.inr hk)

variable {M : Mem}

/-- From the start of a block's main code, the lane ends if it does from wherever it goes. -/
theorem block_ends (hw : p.Runnable) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {l : Id} {b : SbpfBlock} (hl : p.block? l = some b) {n : Nat} (h1 : firstTemp p ≤ n)
    (h2 : n + b.idCount ≤ idBound p) (hB : (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) n b))
    {pre : List Instr} (hpre : (lowerBlock (ctx p) n b).body = pre ++ mainCode (ctx p) n b)
    {s : SbpfState} {σ : LC} (h : Base (ctx p) g u s σ) (hM : SameShape (ssbo σ.cells) M) {d : Dyn} (hd : d.label = l) {prev : Id}
    {stack : List Frame} {po : Nat}
    (hnext : ∀ s' l', After b s s' → follow p s' b.term = some l' → ∀ σ' d' prev' stack' po',
      Base (ctx p) g u s' σ' → SameShape (ssbo σ'.cells) M → d'.label = l' →
      Ends (owns p g u) (compileSbpfWave32 p) M (σ'.th d' 0 prev' stack' po')) :
    Ends (owns p g u) (compileSbpfWave32 p) M (σ.th d (1 + pre.length) prev stack po) := by
  subst hd
  have hb := (block_mem hl).1
  refine wpF_ends (b := lowerBlock (ctx p) n b) (mainCode (ctx p) n b) (1 + pre.length) po hM
    (fun j i hj => by
      rw [Nat.add_assoc]
      refine site_instr hB ?_
      rw [hpre, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj)
    (main_free hw hu hg hb h1 h2 h) fun σ₁ po₁ hM₁ ⟨s', ha, hpost⟩ => ?_
  have hsite : siteAt (compileSbpfWave32 p) d.label (1 + pre.length + (mainCode (ctx p) n b).length) =
      some (.term (lowerBlock (ctx p) n b)) := by
    rw [← site_term hB, hpre, List.length_append]; congr 1; omega
  have hterm : (lowerBlock (ctx p) n b).term = b.term.lower (n + stride * (b.body.length + 2)) := rfl
  have step : ∀ {t}, execTerm (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁)
      (lowerBlock (ctx p) n b) = .ok t → Ends (owns p g u) (compileSbpfWave32 p) M t →
      Ends (owns p g u) (compileSbpfWave32 p) M (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁) := by
    intro t he hend
    refine Ends.pure rfl (fun rv => ?_) hend
    have hs' : siteAt (compileSbpfWave32 p) (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁).dyn.label
      (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁).pc = some (.term (lowerBlock (ctx p) n b)) := hsite
    simp only [laneExec, hs', he, Res.ok_bind]
  have go : ∀ l', follow p s' b.term = some l' → Base (ctx p) g u s' σ₁ →
      execTerm (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁)
        (lowerBlock (ctx p) n b) = .ok ((σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev
          stack po₁).goto (lowerBlock (ctx p) n b) l') →
      Ends (owns p g u) (compileSbpfWave32 p) M
        (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁) := by
    intro l' hf hbase he
    obtain ⟨d', stack', hd', hgo⟩ := goto_th σ₁ d (1 + pre.length + (mainCode (ctx p) n b).length) prev
      stack po₁ (lowerBlock (ctx p) n b) l'
    rw [hgo] at he
    exact step he (hnext s' l' ha hf σ₁ d' _ stack' po₁ hbase hM₁ hd')
  cases ht : b.term with
  | exit =>
    refine step (t := { σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁ with running := false }) ?_ (.stop rfl)
    simp only [execTerm, hterm, ht, SbpfTerm.lower, Thread.leave, LC.th]
  | jmp t =>
    rw [ht] at hpost
    refine go t (by rw [ht]; unfold follow; split <;> rfl) hpost ?_
    simp only [execTerm, hterm, ht, SbpfTerm.lower]
  | br c a src t f =>
    rw [ht] at hpost
    refine go (if (if s'.status = 0 then evalCond c (s'.regs a) (src.val s') else (drainTable p).first t f) = true
      then t else f) ?_ hpost.1 ?_
    · rw [ht]; unfold follow; split <;> rfl
    · simp only [execTerm, hterm, ht, SbpfTerm.lower, LC.getScalar_th hpost.2, Res.ok_bind, Scalar.asBool]

/-- A block other than the entry starts with its main code. -/
theorem enter_ends {l : Id} {b : SbpfBlock} (hl : p.block? l = some b)
    (hne : l ≠ p.entry) {σ : LC} {d : Dyn} (hd : d.label = l) {prev : Id} {stack : List Frame} {po : Nat}
    (h : ∀ n, firstTemp p ≤ n → n + b.idCount ≤ idBound p →
      (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) n b) →
      (lowerBlock (ctx p) n b).body = [] ++ mainCode (ctx p) n b →
      Ends (owns p g u) (compileSbpfWave32 p) M (σ.th d (1 + ([] : List Instr).length) prev stack po)) :
    Ends (owns p g u) (compileSbpfWave32 p) M (σ.th d 0 prev stack po) := by
  subst hd
  obtain ⟨n, h1, h2, hB⟩ := compile_block hl
  have he : b.label ≠ (ctx p).prog.entry := by rw [(block_mem hl).2]; exact hne
  refine Ends.pure rfl (fun rv => ?_) (h n h1 h2 hB (by simp only [lowerBlock, he, ite_false]))
  have hs' : siteAt (compileSbpfWave32 p) (σ.th d 0 prev stack po).dyn.label (σ.th d 0 prev stack po).pc =
    some (.label (lowerBlock (ctx p) n b)) := site_label hB
  simp only [laneExec, hs', show (lowerBlock (ctx p) n b).phis = [] from rfl, Thread.phis, Res.ok_bind, List.nil_append]
  rfl

/-- A stopped lane ends. -/
theorem stopped_ends (hw : p.Runnable) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32) (r : Nat) :
    ∀ {l : Id} {b : SbpfBlock} {s : SbpfState}, s.status ≠ 0 → (drainTable p).dist l = r → p.block? l = some b → l ≠ p.entry →
      ∀ {σ : LC} {d : Dyn} {prev : Id} {stack : List Frame} {po : Nat}, Base (ctx p) g u s σ → SameShape (ssbo σ.cells) M →
      d.label = l → Ends (owns p g u) (compileSbpfWave32 p) M (σ.th d 0 prev stack po) := by
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro l b s hs hr hl hne σ d prev stack po h hM hd
    refine enter_ends hl hne hd fun n h1 h2 hB hpre => ?_
    refine block_ends hw hu hg hl h1 h2 hB hpre h hM hd fun s' l' ha hf σ' d' _ _ _ h' hM' hd' => ?_
    have hs' : s'.status ≠ 0 := fun h0 => hs (ha h0).1
    simp only [follow, hs', ite_false] at hf
    have hbm := block_mem hl
    obtain ⟨⟨b', hb'⟩, hne'⟩ := wf_target hw hbm.1 (drain_mem hf)
    have hlt := hw.exits b hbm.1 l' hf
    rw [hbm.2, hr] at hlt
    exact ih _ hlt hs' rfl hb' hne' h' hM' hd'

/-- From the main code of any block, the lane ends. -/
theorem running_ends (hw : p.Runnable) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32) :
    ∀ (r : Nat) {l : Id} {b : SbpfBlock} {s : SbpfState} {n : Nat} {pre : List Instr},
      p.bound s.cu.toNat (p.hopsAt l) < r → p.block? l = some b → firstTemp p ≤ n → n + b.idCount ≤ idBound p →
      (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) n b) →
      (lowerBlock (ctx p) n b).body = pre ++ mainCode (ctx p) n b →
      ∀ (σ : LC) (d : Dyn) (prev : Id) (stack : List Frame) (po : Nat), Base (ctx p) g u s σ → SameShape (ssbo σ.cells) M →
      d.label = l → Ends (owns p g u) (compileSbpfWave32 p) M (σ.th d (1 + pre.length) prev stack po)
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by omega
  | r + 1, l, b, s, n, pre, hr, hl, h1, h2, hB, hpre => by
    intro σ d prev stack po h hM hd
    have hbm := block_mem hl
    refine block_ends hw hu hg hl h1 h2 hB hpre h hM hd fun s' l' ha hf σ' d' prev' stack' po' h' hM' hd' => ?_
    by_cases hs : s'.status = 0
    · obtain ⟨h0, hcu⟩ := ha hs
      simp only [follow, hs, ite_true] at hf
      obtain ⟨⟨b', hb'⟩, hne'⟩ := wf_target hw hbm.1 (next_mem hf)
      have hlt : p.bound s'.cu.toNat (p.hopsAt l') < p.bound s.cu.toNat (p.hopsAt l) := by
        have hle := p.hopsAt_le l'
        unfold SbpfCfgProg.bound
        by_cases h0 : b.cost = 0
        · have := hw.progress b hbm.1 h0 l' (next_mem hf)
          rw [SbpfCfgProg.block_hops hl, show s'.cu.toNat = s.cu.toNat by omega]
          omega
        · have : s'.cu.toNat + 1 ≤ s.cu.toNat := by omega
          have := Nat.mul_le_mul_right (p.maxHops + 1) this
          rw [Nat.succ_mul] at this
          omega
      exact enter_ends hb' hne' hd' fun n' h1' h2' hB' hpre' =>
        running_ends hw hu hg r (by omega) hb' h1' h2' hB' hpre' _ _ _ _ _ h' hM' hd'
    · simp only [follow, hs, ite_false] at hf
      obtain ⟨⟨b', hb'⟩, hne'⟩ := wf_target hw hbm.1 (drain_mem hf)
      exact stopped_ends hw hu hg _ hs rfl hb' hne' h' hM' hd'

/-! ## From the start -/

/-- Field by field, the record is copied with whatever is loaded. -/
theorem copyIn_free {x : Ctx} {n : Nat} {s : SbpfState} {σ : LC} (hc : Consts x) (hf : Fresh x n) (hu : u < 32)
    (hg : (g + 1) * x.prog.fields * 32 ≤ 2 ^ 32) (h : Loading x g u s 0 σ) : ∀ m, m ≤ 14 →
    wpF (owns x.prog g u) ((List.range m).flatMap (copyIn x n)) (fun σ' => ∃ s', Loading x g u s' m σ') σ
  | 0, _ => ⟨s, h⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, wpF_append]
    refine wpF_mono (fun σ₁ ⟨s₁, h1⟩ => ?_) (copyIn_free hc hf hu hg h m (by omega))
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hk := small_field x.prog (show m < 14 by omega)
    have lt : ∀ i, i < 3 → 3 * m + i < 64 := by intro i hi; omega
    have lt0 : 3 * m < 64 := by omega
    obtain ⟨σ₂, r2, -⟩ := wp_iff.mp (copyIn_step hc hf hu hg (by omega) h1)
    obtain ⟨b, h2, h2'⟩ := h1.base
    have cm := h1.const _ (hc.df m (by omega))
    rw [fieldConst] at cm
    have hvars : Vars IsVar σ₁ := by rintro r ⟨k, hk, rfl⟩; exact ⟨k, h1.var k hk⟩
    have hj : ∀ {is : List Instr}, (∀ i ∈ is, ∃ j, j < 64 ∧ (i.def? = some (tid n j) ∨ i.def? = none)) → LoadsVars is → Local IsVar is := by
      intro is hd hl i hi
      refine ⟨fun r p a e => hl r p a (e ▸ hi), fun r hr => ?_⟩
      obtain ⟨j, hj, h | h⟩ := hd i hi
      · rw [h] at hr; cases hr; exact tid_not_var hf hj
      · rw [h] at hr; cases hr
    refine wpF_split (V := IsVar) (is := [.bin (tid n (3 * m)) .iAdd idBase (x.k (fieldConst m)),
        .accessChain (tid n (3 * m + 1)) idSsbo (tid n (3 * m))])
      (js := [.store (vid m) (tid n (3 * m + 2)) {}]) (j := slot x.prog g u m)
      (σ₁ := (σ₁.bind (tid n (3 * m)) (.u32 (b + BitVec.ofNat 32 (m * 32)))).bind (tid n (3 * m + 1))
        (.ptr ⟨.storageBuffer, 0, 8 * slot x.prog g u m, .u64⟩))
      hvars (hj ?_ ?_) (by simp) (tid_not_var hf (lt 2 (by decide))) (hj ?_ ?_) ?_ ?_ fun v => ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨_, lt0, .inl rfl⟩
      · exact ⟨_, lt 1 (by decide), .inl rfl⟩
    · loads_vars
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi; exact ⟨0, by decide, .inr rfl⟩
    · loads_vars
    · have hs := small_lt hf (r := idSsbo) (by decide)
      simp only [runL, run1, fieldConst, h2, cm, ev_iAdd', LC.getS_bind, old_ne hf hs lt0, ite_false, h1.ssbo, ite_true,
        ElemTy.bytes, fieldIndex hu hg h2' hk, Nat.zero_add]
    · simp only [LC.getS_bind, ite_true]
    · refine wp_mono (fun σ' h' => ⟨s₁.withField m v, h'⟩) (copyIn_step hc hf hu hg (by omega) ?_)
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      refine ⟨g1, g2, g3, g4, fun k hk' => ?_, g6, fun k hk' => ?_⟩
      · rw [LC.vals_setCell, g5 k hk', withField_field, ite_eq_right (by omega)]
      · rw [withField_field]
        by_cases hkm : k = m
        · subst hkm
          have hlt := (List.getElem?_eq_some_iff.mp (g7 k hk')).1
          simp [hlt]
        · rw [LC.cells_setCell, List.getElem?_set_ne (fun e => hkm (slot_inj.mp e).symm), g7 k hk', ite_eq_right hkm]

/-- **A lane of a compiled program ends whatever it loads.** -/
theorem lane_ends (hw : p.Runnable) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {s : SbpfInit} {c : Cells} (hc : Record p g u s c) (hM : SameShape (ssbo c) M) :
    Ends (owns p g u) (compileSbpfWave32 p) M
      { dyn := .entry (compileSbpfWave32 p).entry, regs := (sbpfInterface p).regs (builtins g u) } := by
  have hid := hw.ids
  obtain ⟨b, hb⟩ : ∃ b, p.block? p.entry = some b := by
    unfold SbpfCfgProg.block? SbpfCfgProg.entry
    cases h : p.blocks with
    | nil => exact absurd h hw.nonempty
    | cons b bs => exact ⟨b, by simp⟩
  obtain ⟨n, h1, h2, hB⟩ := compile_block hb
  have hn : n + 64 ≤ idBound p := by
    simp only [SbpfBlock.idCount, stride] at h2; omega
  have hp : 32 + (pool p).length ≤ 2 ^ 32 := by simp only [firstTemp] at h1; omega
  have hf : Fresh (ctx p) n := ⟨h1, by simp only [stride]; omega⟩
  have hbody : (lowerBlock (ctx p) n b).body = prologue (ctx p) n ++ mainCode (ctx p) n b := by
    have : b.label = (ctx p).prog.entry := (block_mem hb).2
    simp only [lowerBlock, this, ite_true]
  have hpro : wpF (owns p g u) (prologue (ctx p) n) (fun σ' => ∃ s', Base (ctx p) g u s' σ')
      ⟨(sbpfInterface p).regs (builtins g u), [], c⟩ := by
    rw [prologue, wpF_append]
    refine wpF_mono (fun σ₁ h' => ?_) (wpF_of_wp (V := fun _ => False) (fun _ h => h.elim) (fun i hi => ?_)
      (prologue_start (consts_ctx p) hf hu hg (starting hp hc)))
    · exact wpF_mono (fun _ ⟨s', h''⟩ => ⟨s', h''.toBase⟩) (copyIn_free (consts_ctx p) hf hu hg h' 14 (Nat.le_refl _))
    · refine ⟨fun r p a e => ?_, fun _ _ => id⟩
      subst e
      simp at hi
  let d : Dyn := .entry p.entry
  have hd : d.label = p.entry := rfl
  rw [compile_entry]
  refine Ends.pure (b := LC.th ⟨(sbpfInterface p).regs (builtins g u), [], c⟩ d 1 0 [] 0) rfl (fun rv => ?_)
    (wpF_ends (b := lowerBlock (ctx p) n b) (prologue (ctx p) n) 1 0 hM (fun j i hj => ?_) hpro fun σ' po' hM' ⟨s', h'⟩ =>
      running_ends hw hu hg _ (Nat.lt_succ_self _) hb h1 h2 hB hbody _ _ _ _ _ h' hM' hd)
  · have hs' : siteAt (compileSbpfWave32 p) (Dyn.entry p.entry).label 0 = some (.label (lowerBlock (ctx p) n b)) := site_label hB
    simp only [laneExec, hs', show (lowerBlock (ctx p) n b).phis = [] from rfl, Thread.phis, Res.ok_bind, List.nil_append]
    rfl
  · refine site_instr hB ?_
    rw [hbody, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj

end

#leanspv_verify_axioms lane_ends

end LeanSpv.Sbpf
