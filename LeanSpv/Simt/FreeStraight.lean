import LeanSpv.Verify.Separate

/-!
# Straight-line code that may load anything (`LeanSpv.Simt.FreeStraight`)

`wpF q is P σ` is `wp q is P σ` when each load from the storage buffer may return any value: the buffer is
changed to hold it just before the load. `wpF_ends` turns it into `Ends`. For code that loads only from the lane's
variables the two are the same (`wpF_of_wp`); for code with one load from the buffer, `wpF_split` asks for `wp` on
every buffer that differs in the word that is loaded.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Vulkan

/-- The register an instruction of straight-line code defines. -/
def Instr.def? : Instr → Option Id
  | .bin r .. | .un r .. | .select r .. | .accessChain r .. | .variable r .. | .load r .. => some r
  | _ => none

/-- Put `v` where the instruction loads from, if it loads from the storage buffer. -/
def havoc (σ : LC) (i : Instr) (v : BitVec 64) : LC := match i with
  | .load _ p _ => match σ.getS p with
    | some (.ptr ⟨.storageBuffer, 0, o, .u64⟩) => σ.setCell (o / 8) v
    | _ => σ
  | _ => σ

def wpF (q : Nat → Bool) : List Instr → (LC → Prop) → LC → Prop
  | [], P, σ => P σ
  | i :: is, P, σ => ∀ v, ∃ σ', run1 q (havoc σ i v) i = some σ' ∧ wpF q is P σ'

variable {q : Nat → Bool}

theorem wpF_append {P : LC → Prop} {js : List Instr} : ∀ {is : List Instr} {σ : LC},
    wpF q (is ++ js) P σ ↔ wpF q is (wpF q js P) σ
  | [], σ => Iff.rfl
  | i :: is, σ => by simp only [List.cons_append, wpF, wpF_append (is := is)]

theorem wpF_mono {P Q : LC → Prop} (h : ∀ σ, P σ → Q σ) : ∀ {is : List Instr} {σ : LC}, wpF q is P σ → wpF q is Q σ
  | [], _, hp => h _ hp
  | _ :: _, _, hp => fun v => let ⟨σ', h1, h2⟩ := hp v; ⟨σ', h1, wpF_mono h h2⟩

/-- An instruction changes only the register it defines. -/
theorem run1_regs {σ σ' : LC} {i : Instr} (h : run1 q σ i = some σ') {r : Id} (hr : i.def? ≠ some r) :
    σ'.getS r = σ.getS r := by
  have b : ∀ {σ : LC} {r' : Id} {s : Scalar}, i.def? = some r' → (σ.bind r' s).getS r = σ.getS r := by
    intro σ r' s he
    rw [LC.getS_bind, ite_eq_right]
    rintro rfl; exact hr he
  unfold run1 at h
  split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact b rfl)
    | (repeat' split at h) <;> cases h <;> first | exact b rfl | rfl

theorem run1_length {σ σ' : LC} {i : Instr} (h : run1 q σ i = some σ') : σ'.cells.length = σ.cells.length := by
  unfold run1 at h
  split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (repeat' split at h) <;> cases h <;> first | rfl | simp

theorem havoc_length (σ : LC) (i : Instr) (v : BitVec 64) : (havoc σ i v).cells.length = σ.cells.length := by
  unfold havoc
  split
  · split
    · simp
    · rfl
  · rfl

/-- Names that hold pointers to variables of the lane. -/
def Vars (V : Id → Prop) (σ : LC) : Prop := ∀ r, V r → ∃ k, σ.getS r = some (varPtr k)

/-- The code loads from variables of the lane only, and does not redefine their names. -/
def Local (V : Id → Prop) (is : List Instr) : Prop :=
  ∀ i ∈ is, (∀ r p a, i = .load r p a → V p) ∧ ∀ r, i.def? = some r → ¬ V r

theorem Local.append {V : Id → Prop} {is js : List Instr} : Local V (is ++ js) ↔ Local V is ∧ Local V js := by
  exact ⟨fun h => ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩,
    fun h i hi => (List.mem_append.mp hi).elim (h.1 i) (h.2 i)⟩

theorem havoc_local {V : Id → Prop} {σ : LC} (hv : Vars V σ) {i : Instr} (hl : ∀ r p a, i = .load r p a → V p) (v : BitVec 64) :
    havoc σ i v = σ := by
  unfold havoc
  split
  · rename_i r p a
    obtain ⟨k, hk⟩ := hv p (hl r p a rfl)
    rw [hk]; rfl
  · rfl

theorem Vars.run1 {V : Id → Prop} {σ σ' : LC} (hv : Vars V σ) {i : Instr} (hd : ∀ r, i.def? = some r → ¬ V r)
    (h : Simt.run1 q σ i = some σ') : Vars V σ' := fun r hr => by
  obtain ⟨k, hk⟩ := hv r hr
  exact ⟨k, by rw [run1_regs h fun e => hd r e hr]; exact hk⟩

theorem wpF_of_wp {V : Id → Prop} {P : LC → Prop} : ∀ {is : List Instr} {σ : LC}, Vars V σ → Local V is → wp q is P σ →
    wpF q is P σ
  | [], _, _, _, h => h
  | i :: is, σ, hv, hl, ⟨σ', h1, h2⟩ => fun v => by
    have hi := hl i (List.mem_cons_self ..)
    refine ⟨σ', by rw [havoc_local hv hi.1]; exact h1, wpF_of_wp (hv.run1 hi.2 h1) (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h2⟩

/-- Code that neither loads from the buffer nor stores does the same whatever is in the buffer. -/
theorem run1_setCell {V : Id → Prop} {σ : LC} (hv : Vars V σ) {i : Instr} (hl : ∀ r p a, i = .load r p a → V p)
    (hs : ∀ p v a, i ≠ .store p v a) (j : Nat) (v : BitVec 64) :
    run1 q (σ.setCell j v) i = (run1 q σ i).map (·.setCell j v) := by
  by_cases hload : ∃ r p a, i = .load r p a
  · obtain ⟨r, p, a, rfl⟩ := hload
    obtain ⟨k, hk⟩ := hv p (hl r p a rfl)
    simp only [run1, LC.getS_setCell, hk, varPtr, LC.vals_setCell]
    cases σ.vals[k]? with
    | none => rfl
    | some o => cases o <;> rfl
  · unfold run1
    split
    case h_7 => exact absurd rfl (hs _ _ _)
    case h_6 => exact absurd ⟨_, _, _, rfl⟩ hload
    all_goals try simp only [LC.getS_setCell]
    all_goals first
      | rfl
      | (repeat' split) <;> first | rfl | simp_all

theorem runL_setCell {V : Id → Prop} (j : Nat) (v : BitVec 64) : ∀ {is : List Instr} {σ : LC}, Vars V σ → Local V is →
    (∀ i ∈ is, ∀ p v a, i ≠ .store p v a) → runL q (σ.setCell j v) is = (runL q σ is).map (·.setCell j v)
  | [], _, _, _, _ => rfl
  | i :: is, σ, hv, hl, hs => by
    have hi := hl i (List.mem_cons_self ..)
    simp only [runL, run1_setCell hv hi.1 (hs i (List.mem_cons_self ..))]
    cases h : run1 q σ i with
    | none => rfl
    | some σ' =>
      exact runL_setCell j v (hv.run1 hi.2 h) (fun j hj => hl j (List.mem_cons_of_mem _ hj))
        fun j hj => hs j (List.mem_cons_of_mem _ hj)

theorem Vars.runL {V : Id → Prop} : ∀ {is : List Instr} {σ σ' : LC}, Vars V σ → Local V is → Simt.runL q σ is = some σ' → Vars V σ'
  | [], _, _, hv, _, h => by cases h; exact hv
  | i :: is, σ, σ', hv, hl, h => by
    simp only [Simt.runL] at h
    split at h
    · rename_i h1
      exact Vars.runL (hv.run1 (hl i (List.mem_cons_self ..)).2 h1) (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h
    · cases h

/-- Code with one load from the buffer, of word `j`. -/
theorem wpF_split {V : Id → Prop} {P : LC → Prop} {is js : List Instr} {r p : Id} {a : Access} {σ σ₁ : LC} {j : Nat}
    (hv : Vars V σ) (hi : Local V is) (hs : ∀ i ∈ is, ∀ p v a, i ≠ .store p v a) (hr : ¬ V r) (hj : Local V js)
    (h1 : runL q σ is = some σ₁) (hp : σ₁.getS p = some (.ptr ⟨.storageBuffer, 0, 8 * j, .u64⟩))
    (h : ∀ v, wp q (is ++ .load r p a :: js) P (σ.setCell j v)) : wpF q (is ++ .load r p a :: js) P σ := by
  rw [wpF_append]
  refine wpF_of_wp hv hi (wp_iff.mpr ⟨σ₁, h1, fun v => ?_⟩)
  have h2 := h v
  rw [wp_append] at h2
  obtain ⟨σ₂, h3, σ', h4, h5⟩ := wp_iff.mp h2
  rw [runL_setCell j v hv hi hs, h1] at h3
  cases h3
  have e : havoc σ₁ (.load r p a) v = σ₁.setCell j v := by
    simp only [havoc, hp, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  refine ⟨σ', by rw [e]; exact h4, wpF_of_wp (V := V) ?_ hj h5⟩
  have hv₁ : Vars V (σ₁.setCell j v) := fun r hr => hv.runL hi h1 r hr
  exact hv₁.run1 (fun r' e => by cases e; exact hr) h4

/-! ## In the semantics -/

theorem Ends.step' {prog : Prog} {M : Mem} {th : Thread} (hr : th.running = true)
    (h : ∀ rv, ∃ t m ev, laneExec prog .free rv th M = .ok (t, m, ev) ∧ (∀ e ∈ ev, OwnEvent q e.1) ∧
      Ends q prog M (t.bump ev)) : Ends q prog M th :=
  .step hr (fun rv => ((h rv).choose, (h rv).choose_spec.choose, (h rv).choose_spec.choose_spec.choose))
    (fun rv => (h rv).choose_spec.choose_spec.choose_spec.1) (fun rv => (h rv).choose_spec.choose_spec.choose_spec.2.1)
    fun rv => (h rv).choose_spec.choose_spec.choose_spec.2.2

/-- A step that touches no memory. -/
theorem Ends.pure {prog : Prog} {M : Mem} {a b : Thread} (hr : a.running = true)
    (h : ∀ rv, laneExec prog .free rv a M = .ok (b, M, [])) (hb : Ends q prog M b) : Ends q prog M a :=
  .step' hr fun rv => ⟨b, M, [], h rv, by simp, hb⟩

theorem run1_free {prog : Prog} {b : Block Instr} {i : Instr} {σ σ' : LC} {d : Dyn} {pc : Nat} {prev : Id}
    {stack : List Frame} {M : Mem} (hM : SameShape (ssbo σ.cells) M) (hs : siteAt prog d.label pc = some (.instr b i))
    {rv : Oracle} (h : run1 q (havoc σ i (BitVec.ofNat 64 rv)) i = some σ') (po : Nat) :
    ∃ t m ev po', laneExec prog .free rv (σ.th d pc prev stack po) M = .ok (t, m, ev) ∧ (∀ e ∈ ev, OwnEvent q e.1) ∧
      t.bump ev = σ'.th d (pc + 1) prev stack po' := by
  obtain ⟨po', hst⟩ := run1_sound (prev := prev) (stack := stack) hs h po
  have hth : (havoc σ i (BitVec.ofNat 64 rv)).th d pc prev stack po = σ.th d pc prev stack po := by
    unfold havoc
    split
    · split <;> rfl
    · rfl
  obtain ⟨t, d', ev, h1, h2, h3, -, -⟩ := hst _ (.refl _ _) rv
  rw [hth] at h1
  have hsite : siteAt prog (σ.th d pc prev stack po).dyn.label (σ.th d pc prev stack po).pc = some (.instr b i) := hs
  -- on this buffer, free memory returns what is there
  have same : laneExec prog .free rv (σ.th d pc prev stack po) (ssbo (havoc σ i (BitVec.ofNat 64 rv)).cells) =
      .ok (t, ssbo d', ev) := by
    simp only [laneExec, hsite] at h1 ⊢
    by_cases hl : ∃ r p a, i = .load r p a
    · obtain ⟨r, p, a, rfl⟩ := hl
      simp only [execInstr, Res.bind_eq_ok] at h1 ⊢
      obtain ⟨s, g1, p', g2, v, g3, g4⟩ := h1
      refine ⟨s, g1, p', g2, v, ?_, g4⟩
      unfold loadCell at g3 ⊢
      by_cases hp : p'.isPrivate = true
      · rw [ite_eq_left hp] at g3 ⊢; exact g3
      · rw [ite_eq_right hp] at g3 ⊢
        obtain ⟨sc, bi, o, ty⟩ := p'
        cases s <;> cases g2
        have hget : σ.getS p = some (.ptr ⟨sc, bi, o, ty⟩) := by
          simp only [Thread.getS, Thread.get, LC.th, Res.bind_eq_ok] at g1
          obtain ⟨w, g5, g6⟩ := g1
          cases hlk : σ.regs.lookup p with
          | none => rw [hlk] at g5; cases g5
          | some w' =>
            rw [hlk] at g5; cases g5
            cases w with
            | comp => cases g6
            | scalar s => cases g6; simp only [LC.getS, hlk]
        have own := h
        have hget' : (havoc σ (.load r p a) (BitVec.ofNat 64 rv)).getS p = some (.ptr ⟨sc, bi, o, ty⟩) := by
          unfold havoc; simp only; split <;> simpa only [LC.getS_setCell] using hget
        simp only [run1, hget'] at own
        split at own
        · rename_i heq; simp only [Option.some.injEq, Scalar.ptr.injEq, Ptr.mk.injEq] at heq
          obtain ⟨rfl, -⟩ := heq; exact absurd rfl hp
        · rename_i heq; simp only [Option.some.injEq, Scalar.ptr.injEq, Ptr.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          split at own
          · rename_i hq
            have e : (havoc σ (.load r p a) (BitVec.ofNat 64 rv)).cells = σ.cells.set (o / 8) (some (BitVec.ofNat 64 rv)) := by
              simp only [havoc, hget]; rfl
            rw [e] at own g3 ⊢
            split at own
            · rename_i w hw
              have hw' := read_ssbo hq.1 hw
              simp only at g3
              rw [hw'] at g3; cases g3
              have hwv : v = BitVec.ofNat 64 rv := by
                rw [List.getElem?_set] at hw
                simp only [ite_true] at hw
                split at hw
                · simp only [Option.some.injEq] at hw; exact hw.symm
                · cases hw
              subst hwv
              have hr := hw'
              simp only [Mem.read, Res.bind_eq_ok] at hw'
              obtain ⟨b', g7, -⟩ := hw'
              simp only [g7, Res.ok_bind, ElemTy.trunc_u64]
              split
              · exact hr
              · rfl
            · cases own
          · cases own
        · cases own
    · have hi : i.plain = true := by
        unfold run1 at h; split at h <;> first | rfl | cases h
      rw [Verify.plain_mode hi (fun r p a e => hl ⟨r, p, a, e⟩) rv rv]; exact h1
  have hM' : SameShape (ssbo (havoc σ i (BitVec.ofNat 64 rv)).cells) M := by
    refine Eq.trans ?_ hM
    simp only [ssbo, List.map_cons, List.map_nil, bufShape, frozen, Buffer.ofWords_length, havoc_length]
    rfl
  have hf := laneExec_free (prog := prog) hM' rv (σ.th d pc prev stack po)
  rw [same] at hf
  cases hx : laneExec prog .free rv (σ.th d pc prev stack po) M with
  | ub => rw [hx] at hf; cases hf
  | ok r =>
    obtain ⟨t', m', ev'⟩ := r
    rw [hx] at hf
    obtain ⟨e1, e2, -, -⟩ := hf
    simp only at e1 e2
    subst e1 e2
    exact ⟨_, m', _, po', rfl, h3, h2⟩

/-- Straight-line code ends if what follows it does. -/
theorem wpF_ends {prog : Prog} {b : Block Instr} {d : Dyn} {prev : Id} {stack : List Frame} {M : Mem} {P : LC → Prop} :
    ∀ (is : List Instr) {σ : LC} (pc po : Nat), SameShape (ssbo σ.cells) M →
    (∀ j i, is[j]? = some i → siteAt prog d.label (pc + j) = some (.instr b i)) → wpF q is P σ →
    (∀ σ' po', SameShape (ssbo σ'.cells) M → P σ' → Ends q prog M (σ'.th d (pc + is.length) prev stack po')) →
    Ends q prog M (σ.th d pc prev stack po)
  | [], σ, pc, po, hM, _, h, hk => hk σ po hM h
  | i :: is, σ, pc, po, hM, hs, h, hk => by
    refine .step' rfl fun rv => ?_
    obtain ⟨σ', h1, h2⟩ := h (BitVec.ofNat 64 rv)
    obtain ⟨t, m, ev, po', h3, h4, h5⟩ := run1_free (prev := prev) (stack := stack) hM (hs 0 i rfl) h1 po
    refine ⟨t, m, ev, h3, h4, ?_⟩
    rw [h5]
    refine wpF_ends is (pc + 1) po' ?_ (fun j i' hj => by rw [Nat.add_right_comm]; exact hs (j + 1) i' (by simpa using hj)) h2
      fun σ'' po'' h6 h7 => ?_
    · refine Eq.trans ?_ hM
      simp only [ssbo, List.map_cons, List.map_nil, bufShape, frozen, Buffer.ofWords_length, run1_length h1, havoc_length]
      rfl
    · have := hk σ'' po'' h6 h7
      rwa [List.length_cons, show pc + (is.length + 1) = pc + 1 + is.length by omega] at this

#leanspv_verify_axioms wpF_ends

end LeanSpv.Simt
