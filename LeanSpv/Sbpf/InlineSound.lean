import LeanSpv.Sbpf.Inline

/-!
# Inlining is correct (`LeanSpv.Sbpf.InlineSound`)

`inline_refines`: a run of `inline p` ends as the run of `p` does, with the same status, registers, window and units. The
two go in step: at each instruction, the frames that `p` has open are in the words behind the window, and the copy that
runs returns to where the last of them does.
-/

namespace LeanSpv.Sbpf

namespace FlatSbpfProg

variable {p : FlatSbpfProg}

/-! ## What a function reaches -/

/-- What the table has to say about a function. -/
structure Live (p : FlatSbpfProg) (e : Nat) (a : Array Bool) : Prop where
  entry : isLive a e = true
  next  : ∀ pc t, pc < p.code.size → isLive a pc = true → t ∈ p.next pc → isLive a t = true

theorem next_lt (hv : p.Verified) {pc t : Nat} (h : t ∈ p.next pc) : t < p.code.size := by
  unfold next at h
  split at h
  · rename_i hi
    have := hv.at hi
    simp only [FlatInsn.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain rfl := List.mem_singleton.mp h; exact this.2
  · rename_i hi
    have := hv.at hi
    simp only [FlatInsn.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain rfl := List.mem_singleton.mp h; exact this.2
  · rename_i hi
    have := hv.at hi
    simp only [FlatInsn.ok, decide_eq_true_eq] at this
    obtain rfl := List.mem_singleton.mp h; exact this
  · rename_i hi
    have := hv.at hi
    simp only [FlatInsn.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact this.1.2
    · exact this.2
  · cases h

theorem reach_live (hv : p.Verified) {e : Nat} (he : e < p.code.size) : Live p e (p.reach e) := by
  unfold reach
  simp only
  split
  · rename_i h
    simp only [closed, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, fun pc t hpc hl ht => (h.2 pc hpc).elim (fun h => by rw [hl] at h; cases h) fun h => h t ht⟩
  · have all : ∀ t, t < p.code.size → isLive (Array.replicate p.code.size true) t = true := fun t ht => by
      simp [isLive, Array.getD_eq_getD_getElem?, ht]
    exact ⟨all e he, fun pc t _ _ ht => all t (next_lt hv ht)⟩

theorem look_eq (e : Nat) : p.look p.reachTable e = p.reach e := by
  unfold look
  split
  · rename_i a ha
    simp only [reachTable, Array.getElem?_map] at ha
    obtain ⟨x, hx, hr⟩ := Option.map_eq_some_iff.mp ha
    have : x = e := by
      rw [Array.getElem?_range] at hx
      split at hx <;> cases hx; rfl
    subst this
    split at hr <;> cases hr; rfl
  · rfl

/-! ## Copies -/

theorem grow_spec (tab : Array (Option (Array Bool))) : ∀ (f i : Nat) (a : Array Inst),
    (∀ (j : Nat) (x : Inst), j < i → a[j]? = some x → ∀ y ∈ p.kids tab j x, y ∈ a) → i ≤ a.size →
    (∀ (j : Nat) (x : Inst), a[j]? = some x → (p.grow tab f i a)[j]? = some x) ∧
      ((∀ (j : Nat) (x : Inst), (p.grow tab f i a)[j]? = some x → ∀ y ∈ p.kids tab j x, y ∈ p.grow tab f i a) ∨
        i + f ≤ (p.grow tab f i a).size)
  | 0, i, a, _, hi => ⟨fun _ _ h => h, .inr hi⟩
  | f + 1, i, a, h, hi => by
    unfold grow
    split
    · rename_i hn
      have : a.size ≤ i := by simpa using hn
      refine ⟨fun _ _ h => h, .inl fun j x hj => h j x ?_ hj⟩
      have := (Array.getElem?_eq_some_iff.mp hj).1; omega
    · rename_i x hx
      have hlt := (Array.getElem?_eq_some_iff.mp hx).1
      have keep : ∀ (j : Nat) (y : Inst), a[j]? = some y → (a ++ (p.kids tab i x).toArray)[j]? = some y := fun j y hj => by
        have := (Array.getElem?_eq_some_iff.mp hj).1
        rw [Array.getElem?_append_left this, hj]
      have sub : ∀ y ∈ a, y ∈ a ++ (p.kids tab i x).toArray := fun y hy => by simp [hy]
      obtain ⟨h1, h2⟩ := grow_spec tab f (i + 1) (a ++ (p.kids tab i x).toArray) (fun j y hj hy z hz => by
        have hja : a[j]? = some y := by
          rw [Array.getElem?_append_left (by omega)] at hy; exact hy
        by_cases e : j = i
        · subst e; rw [hx] at hja; cases hja; simp [hz]
        · exact sub _ (h j y (by omega) hja z hz)) (by simp; omega)
      exact ⟨fun j y hj => h1 j y (keep j y hj), h2.imp_right fun h => by omega⟩

/-- In a program that fits, every call that is reached has its copy. -/
theorem kids_mem (hf : p.Fits) (hn : 0 < p.code.size) {i : Nat} {x : Inst} (h : p.insts[i]? = some x) :
    ∀ y ∈ p.kids p.reachTable i x, y ∈ p.insts := by
  have := (grow_spec (p := p) p.reachTable (maxCode / p.code.size + 1) 0 #[⟨0, 0, 0⟩] (fun _ _ h => by omega) (Nat.zero_le _)).2
  rcases this with h1 | h1
  · exact h1 i x h
  · have h2 : p.insts.size ≤ maxCode / p.code.size := (Nat.le_div_iff_mul_le hn).mpr hf.code
    have h1 : 0 + (maxCode / p.code.size + 1) ≤ p.insts.size := h1
    omega

theorem first_inst : p.insts[0]? = some ⟨0, 0, 0⟩ :=
  (grow_spec (p := p) p.reachTable (maxCode / p.code.size + 1) 0 #[⟨0, 0, 0⟩] (fun _ _ h => by omega) (Nat.zero_le _)).1 0 _ rfl

theorem find_spec {a : Array Inst} (hint : Array Nat) {x : Inst} (h : x ∈ a) : a[find a hint x]? = some x := by
  unfold find
  simp only
  split
  · assumption
  · have hm : x ∈ a.toList := Array.mem_toList_iff.mpr h
    have hl := List.idxOf_lt_length_of_mem hm
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]

theorem depth_le {a : Array Inst} {x : Inst} (h : x ∈ a) : 5 * x.depth ≤ spills a := by
  have : ∀ l : List Inst, x ∈ l → x.depth ≤ l.foldr (fun x m => max x.depth m) 0 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons y l ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact Nat.mul_le_mul_left 5 (this _ (Array.mem_toList_iff.mpr h))

/-! ## The code of the copies -/

theorem inline_at (hn : 0 < p.code.size) {i pc : Nat} {x : Inst} (hx : p.insts[i]? = some x) (hpc : pc < p.code.size) :
    ∃ hint, p.inline.code[i * p.code.size + pc]? = some (p.copyInsn p.reachTable p.insts hint i x pc) := by
  have hi := (Array.getElem?_eq_some_iff.mp hx).1
  have hlt : i * p.code.size + pc < p.insts.size * p.code.size := by
    have := Nat.mul_le_mul_right p.code.size (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this; omega
  have h1 : (i * p.code.size + pc) / p.code.size = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hpc, Nat.add_zero]
  have h2 : (i * p.code.size + pc) % p.code.size = pc := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hpc]
  refine ⟨hints p.insts (p.insts.size * p.code.size + 1), ?_⟩
  simp only [inline, Array.getElem?_ofFn, hlt, dite_true, h1, h2, hx]

theorem inline_size : p.inline.code.size = p.insts.size * p.code.size := by simp [inline]

/-! ## States -/

/-- The same but for the words behind the window. -/
structure Same (p : FlatSbpfProg) (s t : SbpfState) : Prop where
  regs   : t.regs = s.regs
  cu     : t.cu = s.cu
  status : t.status = s.status
  mem    : ∀ w, w < p.memWords → t.mem w = s.mem w

theorem wordAt_lt {q : SbpfCfgProg} {w : SbpfSize} {a : BitVec 64} {i : Nat} (h : wordAt q w a = some i) : i < q.memWords := by
  unfold wordAt at h
  simp only at h
  split at h
  · rename_i h'; cases h; exact h'.2
  · cases h

/-- An instruction of the program does the same, and leaves the words behind the window alone. -/
theorem Same.step {s t : SbpfState} (h : Same p s t) {i : SbpfInsn} (hi : i.source = true) :
    Same p (stepInsn p.window s i) (stepInsn p.inline.window t i) ∧
      ∀ w, p.memWords ≤ w → (stepInsn p.inline.window t i).mem w = t.mem w := by
  have hw : wordAt p.inline.window = wordAt p.window := rfl
  have hb : bitAt p.inline.window = bitAt p.window := rfl
  obtain ⟨tr, tm, tc, ts⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3
  have hsrc : ∀ src : SbpfSrc, src.val ⟨s.regs, tm, s.cu, s.status⟩ = src.val s := fun src => by cases src <;> rfl
  have set : ∀ d v, Same p (s.setReg d v) (SbpfState.setReg ⟨s.regs, tm, s.cu, s.status⟩ d v) := fun d v => ⟨rfl, rfl, rfl, h4⟩
  have stop : ∀ c, Same p { s with status := c } ⟨s.regs, tm, s.cu, c⟩ := fun c => ⟨rfl, rfl, rfl, h4⟩
  unfold stepInsn
  simp only
  split
  · exact ⟨⟨rfl, rfl, rfl, h4⟩, fun _ _ => rfl⟩
  cases i with
  | alu w op d src =>
    simp only [hsrc]
    split
    · exact ⟨set _ _, fun _ _ => rfl⟩
    · exact ⟨stop _, fun _ _ => rfl⟩
  | be w d => exact ⟨set _ _, fun _ _ => rfl⟩
  | lddw d v => exact ⟨set _ _, fun _ _ => rfl⟩
  | load w d b off =>
    simp only [hw, hb]
    split
    · rename_i j hj
      rw [h4 j (wordAt_lt hj)]; exact ⟨set _ _, fun _ _ => rfl⟩
    · exact ⟨stop _, fun _ _ => rfl⟩
  | store w b off src =>
    simp only [hw, hb, hsrc]
    split
    · rename_i j hj
      have hlt : j < p.memWords := wordAt_lt hj
      rw [h4 j hlt]
      refine ⟨⟨rfl, rfl, rfl, fun w hw => ?_⟩, fun w hw => ?_⟩
      · simp only [SbpfState.setMem]; split
        · rfl
        · exact h4 w hw
      · simp only [SbpfState.setMem]; rw [ite_eq_right (by omega)]
    · exact ⟨stop _, fun _ _ => rfl⟩
  | spill | fill | trap => cases hi

/-- Register `6 + k` is in word `5 * v + k` behind the window. -/
def Kept (p : FlatSbpfProg) (v : Nat) (regs : SbpfReg → BitVec 64) (m : Nat → BitVec 64) : Prop :=
  ∀ r : SbpfReg, saved r = true → m (p.memWords + (5 * v + (r.val - 6))) = regs r

theorem opening_run {v : Nat} (hv : 5 * v + 5 ≤ p.inline.spillWords) {t : SbpfState} (h0 : t.status = 0) :
    let t' := (p.opening v).foldl (stepInsn p.inline.window) t
    t'.regs = (p.enter t).regs ∧ t'.cu = t.cu ∧ t'.status = t.status ∧ (∀ w, w < p.memWords + 5 * v → t'.mem w = t.mem w) ∧
      Kept p v t.regs t'.mem := by
  have hs : p.inline.window.spillWords = p.inline.spillWords := rfl
  have hm : p.inline.window.memWords = p.memWords := rfl
  have c0 : 5 * v < p.inline.spillWords := by omega
  have c1 : 5 * v + 1 < p.inline.spillWords := by omega
  have c2 : 5 * v + 2 < p.inline.spillWords := by omega
  have c3 : 5 * v + 3 < p.inline.spillWords := by omega
  have c4 : 5 * v + 4 < p.inline.spillWords := by omega
  simp only [opening, List.foldl_cons, List.foldl_nil, stepInsn, h0, hs, hm, c0, c1, c2, c3, c4, ne_eq, not_true_eq_false, ite_false,
    ite_true, SbpfState.setMem, evalAlu, evalAlu64, SbpfSrc.val, SbpfState.setReg, enter, true_and]
  refine ⟨fun w hw => ?_, fun r hr => ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [saved, decide_eq_true_eq] at hr
    have : ∀ r : SbpfReg, 6 ≤ r.val ∧ r.val ≤ 10 → r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by decide
    have := this r hr
    have v6 : (6 : SbpfReg).val - 6 = 0 := rfl
    have v7 : (7 : SbpfReg).val - 6 = 1 := rfl
    have v8 : (8 : SbpfReg).val - 6 = 2 := rfl
    have v9 : (9 : SbpfReg).val - 6 = 3 := rfl
    have v10 : (10 : SbpfReg).val - 6 = 4 := rfl
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [v6, v7, v8, v9, v10]

theorem closing_run {v : Nat} (hv : 5 * v + 5 ≤ p.inline.spillWords) {t : SbpfState} (h0 : t.status = 0) {fr : Frame}
    (hk : Kept p v fr.regs t.mem) : (closing v).foldl (stepInsn p.inline.window) t = fr.restore t := by
  have hs : p.inline.window.spillWords = p.inline.spillWords := rfl
  have hm : p.inline.window.memWords = p.memWords := rfl
  have c0 : 5 * v < p.inline.spillWords := by omega
  have c1 : 5 * v + 1 < p.inline.spillWords := by omega
  have c2 : 5 * v + 2 < p.inline.spillWords := by omega
  have c3 : 5 * v + 3 < p.inline.spillWords := by omega
  have c4 : 5 * v + 4 < p.inline.spillWords := by omega
  have k6 := hk 6 (by decide)
  have k7 := hk 7 (by decide)
  have k8 := hk 8 (by decide)
  have k9 := hk 9 (by decide)
  have k10 := hk 10 (by decide)
  simp only [closing, List.foldl_cons, List.foldl_nil, stepInsn, h0, hs, hm, c0, c1, c2, c3, c4, ne_eq, not_true_eq_false, ite_false,
    ite_true, SbpfState.setReg, Frame.restore]
  congr 1
  funext r
  have k6 : t.mem (p.memWords + 5 * v) = fr.regs 6 := k6
  have k7 : t.mem (p.memWords + (5 * v + 1)) = fr.regs 7 := k7
  have k8 : t.mem (p.memWords + (5 * v + 2)) = fr.regs 8 := k8
  have k9 : t.mem (p.memWords + (5 * v + 3)) = fr.regs 9 := k9
  have k10 : t.mem (p.memWords + (5 * v + 4)) = fr.regs 10 := k10
  rw [k6, k7, k8, k9, k10]
  have : ∀ r : SbpfReg, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by decide
  have := this r
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The runs -/

/-- The open frames are behind the window, and copy `x` returns to the last of them. -/
def Links (p : FlatSbpfProg) : List Frame → Inst → (Nat → BitVec 64) → Prop
  | [], _, _ => True
  | fr :: fs, x, m => ∃ i y, p.insts[i]? = some y ∧ y.depth = fs.length ∧ isLive (p.reach y.entry) fr.ret = true ∧ y.entry < p.code.size ∧
      fr.ret < p.code.size ∧ x.ret = i * p.code.size + fr.ret ∧ Kept p fs.length fr.regs m ∧ Links p fs y m

theorem Links.mono : ∀ {fs : List Frame} {x : Inst} {m m' : Nat → BitVec 64}, Links p fs x m →
    (∀ w, p.memWords ≤ w → w < p.memWords + 5 * fs.length → m' w = m w) → Links p fs x m'
  | [], _, _, _, _, _ => trivial
  | fr :: fs, x, m, m', ⟨i, y, h1, h2, h3, h4, h5, h6, h7, h8⟩, h => by
    simp only [List.length_cons] at h
    refine ⟨i, y, h1, h2, h3, h4, h5, h6, fun r hr => ?_, h8.mono fun w hw hw' => h w hw (by omega)⟩
    rw [← h7 r hr]
    simp only [saved, decide_eq_true_eq] at hr
    exact h _ (by omega) (by omega)

/-- **The runs go in step.** -/
theorem run_same (hv : p.Verified) (hf : p.Fits) : ∀ (f pc i : Nat) (fs : List Frame) (x : Inst) (s t : SbpfState),
    p.insts[i]? = some x → x.depth = fs.length → x.entry < p.code.size → isLive (p.reach x.entry) pc = true → pc < p.code.size →
    Links p fs x t.mem → Same p s t → Same p (p.runFuel f pc fs s) (p.inline.runFuel f (i * p.code.size + pc) t)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | f + 1, pc, i, fs, x, s, t, hx, hd, he, hl, hpc, hlk, h => by
    have hn : 0 < p.code.size := by omega
    obtain ⟨hint, hq⟩ := inline_at hn hx hpc
    have hlive := reach_live hv he
    have hi := Array.getElem?_eq_getElem hpc
    have hok := hv pc hpc
    have next := fun t ht => hlive.next pc t hpc hl ht
    obtain ⟨tr, tm, tc, ts⟩ := t
    obtain ⟨g1, g2, g3, g4⟩ := h
    simp only at g1 g2 g3 g4 hlk
    subst g1 g2 g3
    unfold runFuel JumpProg.runFuel
    simp only [hi, hq]
    split
    · exact ⟨rfl, rfl, rfl, g4⟩
    rename_i hs0
    have hs0 : s.status = 0 := Classical.not_not.mp hs0
    split
    · exact ⟨rfl, rfl, rfl, g4⟩
    have h1 : Same p { s with cu := s.cu - 1 } ⟨s.regs, tm, s.cu - 1, s.status⟩ := ⟨rfl, rfl, rfl, g4⟩
    generalize hI : p.code[pc] = I at hi hok
    simp only [copyInsn, look_eq, hl, hi, ite_true]
    cases I with
    | insn a =>
      simp only [FlatInsn.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨h2, h3⟩ := h1.step hok.1
      simp only [h2.status]
      split
      · exact h2
      · rw [Nat.add_assoc]
        exact run_same hv hf f (pc + 1) i fs x _ _ hx hd he (next _ (by simp [FlatSbpfProg.next, hi])) hok.2
          (hlk.mono fun w hw _ => h3 w hw) h2
    | ja a =>
      simp only [FlatInsn.ok, decide_eq_true_eq] at hok
      exact run_same hv hf f a i fs x _ _ hx hd he (next _ (by simp [FlatSbpfProg.next, hi])) hok hlk h1
    | jcc c d src a =>
      simp only [FlatInsn.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hsrc : ∀ src : SbpfSrc, src.val (⟨s.regs, tm, s.cu - 1, s.status⟩ : SbpfState) = src.val ({ s with cu := s.cu - 1 } : SbpfState) :=
        fun src => by cases src <;> rfl
      simp only [hsrc]
      split
      · exact run_same hv hf f a i fs x _ _ hx hd he (next _ (by simp [FlatSbpfProg.next, hi])) hok.1.2 hlk h1
      · rw [Nat.add_assoc]
        exact run_same hv hf f (pc + 1) i fs x _ _ hx hd he (next _ (by simp [FlatSbpfProg.next, hi])) hok.2 hlk h1
    | call a =>
      simp only [FlatInsn.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [hd]
      split
      · rename_i hlt
        have hmem : (⟨a, x.depth + 1, i * p.code.size + (pc + 1)⟩ : Inst) ∈ p.insts := by
          refine kids_mem hf hn hx _ ?_
          simp only [kids, hd, hlt, ite_true, look_eq, List.mem_filterMap, List.mem_range]
          exact ⟨pc, hpc, by simp [hl, hi]⟩
        have hc := find_spec hint hmem
        have hsp := depth_le hmem
        simp only [hd] at hc hsp hmem ⊢
        obtain ⟨r1, r2, r3, r4, r5⟩ := opening_run (p := p) (v := fs.length) (t := ⟨s.regs, tm, s.cu - 1, s.status⟩)
          (by show _ ≤ spills p.insts; omega) hs0
        refine run_same hv hf f a _ (⟨pc + 1, s.regs⟩ :: fs) _ _ _ hc rfl hok.1 (reach_live hv hok.1).entry hok.1
          ⟨i, x, hx, hd, next _ (by simp [FlatSbpfProg.next, hi]), he, hok.2, rfl, ?_, hlk.mono fun w _ hw => r4 w hw⟩ ?_
        · exact r5
        · exact ⟨r1, r2, r3, fun w hw => (r4 w (by omega)).trans (g4 w hw)⟩
      · -- too many calls: the copy stops with a trap
        have e : stepInsn p.inline.window ⟨s.regs, tm, s.cu - 1, s.status⟩ .trap =
            ⟨s.regs, tm, s.cu - 1, Status.callDepth⟩ := by
          simp only [stepInsn, hs0, ne_eq, not_true_eq_false, ite_false]
        simp only [e]
        rw [ite_eq_left (by decide)]
        exact ⟨rfl, rfl, rfl, g4⟩
    | exit =>
      cases fs with
      | nil => simp only [hd, List.length_nil, ite_true]; exact h1
      | cons fr fs =>
        obtain ⟨j, y, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hlk
        have hx' : x ∈ p.insts := Array.mem_of_getElem? hx
        have hsp := depth_le hx'
        simp only [hd, List.length_cons, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, k6] at hsp ⊢
        have hr := closing_run (p := p) (v := fs.length) (t := ⟨s.regs, tm, s.cu - 1, s.status⟩) (fr := fr)
          (by show _ ≤ spills p.insts; omega) hs0 k7
        rw [hr]
        exact run_same hv hf f fr.ret j fs y _ _ k1 k2 k4 k3 k5 k8 ⟨rfl, rfl, rfl, g4⟩

/-- **Inlining preserves what a program does**: the same status, registers, units and window. -/
theorem inline_refines (hv : p.Verified) (hf : p.Fits) (s : SbpfInit) : Same p (p.eval s) (p.inline.eval s) := by
  have refl : Same p s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  by_cases hn : 0 < p.code.size
  · have := run_same hv hf (s.cu.toNat + 1) 0 0 [] ⟨0, 0, 0⟩ s s first_inst rfl hn (reach_live hv hn).entry hn trivial refl
    rw [Nat.zero_mul, Nat.zero_add] at this; exact this
  · have h0 : p.code.size = 0 := by omega
    have h1 : p.inline.code.size = 0 := by rw [inline_size, h0, Nat.mul_zero]
    have e1 : p.code[0]? = none := by simp [h0]
    have e2 : p.inline.code[0]? = none := by simp [h1]
    simp only [eval, final, runFuel, e1, JumpProg.eval, JumpProg.final, JumpProg.runFuel, e2]
    exact refl

/-! ## The inlined program can be compiled -/

theorem copy_user (hv : p.Verified) (tab : Array (Option (Array Bool))) (a : Array Inst) (hint : Array Nat) (i : Nat) (x : Inst)
    (pc : Nat) : (p.copyInsn tab a hint i x pc).user = true ∧ ∀ t is, p.copyInsn tab a hint i x pc = .ja t is → is.length ≤ 6 := by
  unfold copyInsn
  simp only
  split
  · split
    · rename_i s hs
      have := hv.at hs
      simp only [FlatInsn.ok, Bool.and_eq_true] at this
      refine ⟨?_, fun _ _ h => by cases h⟩
      have h := this.1
      cases s <;> first | exact h | cases h
    · exact ⟨rfl, fun _ _ h => by cases h; decide⟩
    · rename_i hs
      have := hv.at hs
      simp only [FlatInsn.ok, Bool.and_eq_true] at this
      exact ⟨by simp only [JumpInsn.user, Bool.and_eq_true]; exact this.1.1, fun _ _ h => by cases h⟩
    · split
      · exact ⟨rfl, fun _ _ h => by cases h; simp [opening]⟩
      · exact ⟨rfl, fun _ _ h => by cases h⟩
    · split
      · exact ⟨rfl, fun _ _ h => by cases h⟩
      · exact ⟨rfl, fun _ _ h => by cases h; simp [closing]⟩
    · exact ⟨rfl, fun _ _ h => by cases h⟩
  · exact ⟨rfl, fun _ _ h => by cases h⟩

theorem inline_user (hv : p.Verified) {j : Nat} {i : JumpInsn} (h : p.inline.code[j]? = some i) :
    i.user = true ∧ ∀ t is, i = .ja t is → is.length ≤ 6 := by
  obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp h
  simp only [inline, Array.getElem_ofFn] at h2
  subst h2
  split
  · exact copy_user hv _ _ _ _ _ _
  · exact ⟨rfl, fun _ _ h => by cases h⟩

/-- A program without calls is its only copy. -/
theorem insts_callFree (h : p.callFree = true) : p.insts = #[⟨0, 0, 0⟩] := by
  have hk : ∀ tab i x, p.kids tab i x = [] := by
    intro tab i x
    unfold kids
    split
    · simp only [List.filterMap_eq_nil_iff, List.mem_range]
      intro pc _
      split
      · split
        · rename_i t ht
          simp only [callFree, Array.all_eq_true] at h
          obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp ht
          have := h pc h1
          rw [h2] at this; cases this
        · rfl
      · rfl
    · rfl
  have hg : ∀ f, p.grow p.reachTable f 1 #[⟨0, 0, 0⟩] = #[⟨0, 0, 0⟩] := fun f => by cases f <;> simp [grow]
  unfold insts
  simp only [grow, hk]
  exact hg _

/-- **Which programs fit**: those without calls, up to a million instructions and 512 megabytes of memory for each
lane. -/
theorem fits_of_bounds (h : p.callFree = true) (hn : p.code.size ≤ maxCode) (hm : p.memWords ≤ maxMem) : p.Fits := by
  have := insts_callFree h
  exact ⟨by rw [this]; simpa using hn, by rw [this]; simpa [spills] using hm⟩

#leanspv_verify_axioms inline_refines
#leanspv_verify_axioms fits_of_bounds

end FlatSbpfProg

end LeanSpv.Sbpf
