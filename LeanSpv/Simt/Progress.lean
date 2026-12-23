import LeanSpv.Simt.Hierarchy

/-!
# A subgroup in lockstep does not get stuck (`LeanSpv.Simt.Progress`)

Under `Lockstep`, the strongest policy, a step needs the lanes of a dynamic block to be at one instruction and no other
lane to be on its way there. `Lock.progress` finds such a block in every state that a program without calls reaches:
dynamic blocks have a key (`Dyn.key`), a lane that may still reach a block has a smaller key than the block
(`mayReach_key`), and so the block with the least key waits for nobody.

The key is the path from the entry block, where each construct comes after what is inside it: the case constructs of a
switch in their order, then the continue target, then the merge block.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

/-! ## Lexicographic order -/

def lexLt : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => decide (a < b) || (a == b && lexLt as bs)

theorem lexLt_irrefl : ∀ a, lexLt a a = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as]

theorem lexLt_trans : ∀ {a b c : List Nat}, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | _, [], _, h, _ => by simp [lexLt] at h
  | _, _ :: _, [], _, h => by simp [lexLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact .inl (Nat.lt_trans h1 h2)
    · exact .inl h1
    · exact .inl h2
    · exact .inr ⟨rfl, lexLt_trans h1 h2⟩

theorem lexLt_append (c a b : List Nat) : lexLt (c ++ a) (c ++ b) = lexLt a b := by
  induction c with
  | nil => rfl
  | cons x c ih => simp [lexLt, ih]

theorem lexLt_right {a b : List Nat} (s : List Nat) (h : lexLt a b = true) : lexLt a (b ++ s) = true := by
  induction b generalizing a with
  | nil => simp [lexLt] at h
  | cons y b ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      simp only [lexLt, List.cons_append, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact h.imp_right fun h => ⟨h.1, ih h.2⟩

theorem lexLt_prefix (a : List Nat) (x : Nat) (s : List Nat) : lexLt a (a ++ x :: s) = true := by
  have := lexLt_append a [] (x :: s)
  rw [List.append_nil] at this
  rw [this]; rfl

/-- A list of things with keys has one with a least key. -/
theorem exists_least {α : Type} (k : α → List Nat) : ∀ {l : List α}, l ≠ [] →
    ∃ u ∈ l, ∀ t ∈ l, lexLt (k t) (k u) = false
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp [lexLt_irrefl]⟩
  | a :: b :: l, _ => by
    obtain ⟨u, hu, h⟩ := exists_least k (l := b :: l) (by simp)
    cases ha : lexLt (k a) (k u)
    · refine ⟨u, List.mem_cons_of_mem _ hu, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ha
      · exact h t ht
    · refine ⟨a, by simp, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact lexLt_irrefl _
      · cases hx : lexLt (k t) (k a)
        · rfl
        · exact absurd (h t ht) (by rw [lexLt_trans hx ha]; simp)

/-! ## Keys of dynamic blocks -/

/-- Place of `l` among the case constructs of block `h`. -/
def casePos (prog : Prog) (h l : Id) : Nat := match prog.block? h with
  | some b => (caseTargets b.term).idxOf l
  | none => 0

def Dyn.key (prog : Prog) : Dyn → List Nat
  | .entry _ => []
  | .step p l => p.key prog ++ [0, casePos prog p.label l]
  | .cont it _ => it.key prog ++ [1, 0]
  | .merge h _ => h.key prog ++ [2, 0]
  | .call c _ _ => c.key prog ++ [3, 0]

variable {prog : Prog}

/-- `e` is inside the construct of `f`, before its merge block and before the case constructs it may still reach. -/
def Frame.Has (prog : Prog) (f : Frame) (e : Dyn) : Prop :=
  ∃ x y r, e.key prog = f.header.key prog ++ x :: y :: r ∧ x < 2 ∧
    ∀ l ∈ f.cases, x = 0 ∧ y < casePos prog f.header.label l

/-- The current iteration of a loop is one of the loop, and its case constructs are listed in order. -/
def Frame.Ok (prog : Prog) (f : Frame) : Prop :=
  (∀ c it, f.cont = some (c, it) → (it = f.header ∧ f.cases = []) ∨ f.Has prog it) ∧
    f.cases.Pairwise fun a b => casePos prog f.header.label a < casePos prog f.header.label b

/-- The frames `fs` are open around `e`, innermost first. -/
def Nest (prog : Prog) : Dyn → List Frame → Prop
  | _, [] => True
  | e, f :: fs => f.Has prog e ∧ (∀ c it, f.cont = some (c, it) → ∃ y r, e.key prog = it.key prog ++ 0 :: y :: r) ∧
      f.Ok prog ∧ Nest prog f.header fs

/-- `Nest` for a block that has just opened the first frame. -/
def Chain (prog : Prog) : List Frame → Prop
  | [] => True
  | f :: fs => f.Ok prog ∧ Nest prog f.header fs

theorem Nest.chain {e : Dyn} : ∀ {fs : List Frame}, Nest prog e fs → Chain prog fs
  | [], _ => trivial
  | _ :: _, h => h.2.2

theorem Frame.Has.child {f : Frame} {e e' : Dyn} {s : List Nat} (h : f.Has prog e) (hs : e'.key prog = e.key prog ++ s) :
    f.Has prog e' := by
  obtain ⟨x, y, r, h1, h2⟩ := h
  exact ⟨x, y, r ++ s, by rw [hs, h1]; simp, h2⟩

theorem Nest.child {e e' : Dyn} {s : List Nat} (hs : e'.key prog = e.key prog ++ s) :
    ∀ {fs : List Frame}, Nest prog e fs → Nest prog e' fs
  | [], _ => trivial
  | f :: fs, h => ⟨h.1.child hs, fun c it hc => by
      obtain ⟨y, r, h1⟩ := h.2.1 c it hc
      exact ⟨y, r ++ s, by rw [hs, h1]; simp⟩, h.2.2⟩

/-- A frame that is open around `e`, wherever it is on the stack. -/
theorem Nest.mem {f : Frame} : ∀ {fs : List Frame} {e : Dyn}, Nest prog e fs → f ∈ fs →
    f.Has prog e ∧ ∀ c it, f.cont = some (c, it) → ∃ y r, e.key prog = it.key prog ++ 0 :: y :: r
  | g :: fs, e, h, hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨h.1, h.2.1⟩
    · obtain ⟨x, y, r, h1, -⟩ := h.1
      exact Nest.mem (Nest.child (e' := e) h1 h.2.2.2) hf

/-- **What a lane may still reach comes later.** -/
theorem mayReach_key {e : Dyn} {pc : Nat} {fs : List Frame} (hn : Nest prog e fs) :
    ∀ d, mayReach e pc fs d = true → lexLt (e.key prog) (d.key prog) = true := by
  intro d
  have from_ : ∀ {p : Dyn} {x : Nat} {s : List Nat}, (e = p ∨ lexLt (e.key prog) (p.key prog) = true) →
      lexLt (e.key prog) (p.key prog ++ x :: s) = true := by
    rintro p x s (rfl | h)
    · exact lexLt_prefix _ _ _
    · exact lexLt_right _ h
  induction d with
  | entry _ => simp [mayReach]
  | step p l ih =>
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, Dyn.key]
    rintro ((h | h) | ⟨f, hf, rfl, hl⟩)
    · exact from_ (.inl h)
    · exact from_ (.inr (ih h))
    · obtain ⟨x, y, r, h1, -, h2⟩ := (hn.mem hf).1
      obtain ⟨rfl, h3⟩ := h2 l hl
      rw [h1, lexLt_append]; simp [lexLt, h3]
  | merge h l ih =>
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, Dyn.key]
    rintro ((h | h) | ⟨f, hf, rfl, -⟩)
    · exact from_ (.inl h)
    · exact from_ (.inr (ih h))
    · obtain ⟨x, y, r, h1, h2, -⟩ := (hn.mem hf).1
      rw [h1, lexLt_append]; simp [lexLt, h2]
  | cont it l ih =>
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Dyn.key]
    rintro ((h | h) | ⟨f, hf, hc⟩)
    · exact from_ (.inl h)
    · exact from_ (.inr (ih h))
    · obtain ⟨y, r, h1⟩ := (hn.mem hf).2 l it hc
      rw [h1, lexLt_append]; simp [lexLt]
  | call p k l ih =>
    simp only [mayReach, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Dyn.key]
    rintro (⟨h, -⟩ | h)
    · exact from_ (.inl h)
    · exact from_ (.inr (ih h))

/-! ## Branches keep the frames in order -/

theorem idxOf_sorted {l : List Id} (h : l.Nodup) : l.Pairwise fun a b => l.idxOf a < l.idxOf b := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [h.idxOf_getElem i hi, h.idxOf_getElem j hj]
  exact hij

theorem nodup_eraseDups : ∀ (n : Nat) (l : List Id), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    have hle : (l.filter fun b => !b == a).length ≤ n :=
      Nat.le_trans (List.length_filter_le ..) (by simpa using h)
    exact ⟨by simp, nodup_eraseDups n _ hle⟩

theorem caseTargets_nodup (t : Term) : (caseTargets t).Nodup := by
  unfold caseTargets
  split
  · exact nodup_eraseDups _ _ (Nat.le_refl _)
  · exact List.nodup_nil

theorem after_sorted {R : Id → Id → Prop} {l : Id} : ∀ {cs : List Id}, cs.Pairwise R → l ∈ cs →
    (after l cs).Pairwise R ∧ ∀ x ∈ after l cs, R l x
  | y :: cs, h, hl => by
    rw [List.pairwise_cons] at h
    unfold after
    split
    · rename_i hy; subst hy; exact ⟨h.2, h.1⟩
    · rename_i hy
      exact after_sorted h.2 ((List.mem_cons.mp hl).resolve_left fun e => hy e.symm)

theorem openFrame_chain {d : Dyn} {b : Block Instr} (hb : prog.block? d.label = some b) {fs : List Frame}
    (h : Nest prog d fs) : Chain prog (openFrame d (caseTargets b.term) b.merge fs) := by
  have fresh : ∀ (m c : Id) (hc : Option (Id × Dyn)), (hc = none ∨ hc = some (c, d)) →
      Chain prog (⟨d, m, hc, []⟩ :: fs) := fun m c hc h' =>
    ⟨⟨fun c' it hi => by rcases h' with rfl | rfl <;> cases hi; exact .inl ⟨rfl, rfl⟩, .nil⟩, h⟩
  cases b.merge with
  | none => exact h.chain
  | selectionMerge m =>
    refine ⟨⟨fun c it hc => (by cases hc), ?_⟩, h⟩
    simp only [casePos, hb]
    exact idxOf_sorted (caseTargets_nodup _)
  | loopMerge m c =>
    cases fs with
    | nil => exact fresh m c _ (.inr rfl)
    | cons f fs =>
      simp only [openFrame]
      split
      · exact ⟨⟨fun c' it hi => by cases hi; exact .inr h.1, h.2.2.1.2⟩, h.2.2.2⟩
      · exact fresh m c _ (.inr rfl)

theorem reconverge_nest {l : Id} : ∀ {fs : List Frame} {d : Dyn} {fs' : List Frame}, Chain prog fs →
    reconverge l fs = some (d, fs') → Nest prog d fs'
  | [], _, _, _, h => by cases h
  | f :: fs, d, fs', hc, h => by
    have rest := fun h => reconverge_nest (l := l) (d := d) (fs' := fs') hc.2.chain h
    unfold reconverge at h
    split at h
    · cases h; exact hc.2.child (s := [2, 0]) rfl
    · split at h
      · rename_i c it hcont
        split at h
        · cases h
          refine ⟨?_, fun _ _ h => (by cases h), ⟨fun _ _ h => (by cases h), hc.1.2⟩, hc.2⟩
          rcases hc.1.1 c it hcont with ⟨rfl, h1⟩ | h1
          · exact ⟨1, 0, [], rfl, by decide, fun l hl => by rw [show f.cases = [] from h1] at hl; cases hl⟩
          · exact Frame.Has.child (s := [1, 0]) h1 rfl
        · exact rest h
      · exact rest h

/-- **A branch leads to a block inside the constructs that stay open.** -/
theorem branchTo_nest {d : Dyn} {b : Block Instr} (hb : prog.block? d.label = some b) {fs : List Frame} {l : Id}
    (hl : l ∈ b.term.succs) (h : Nest prog d fs) :
    Nest prog (branchTo d (caseTargets b.term) b.merge fs l).1 (branchTo d (caseTargets b.term) b.merge fs l).2 := by
  have hc := openFrame_chain hb h
  -- a block that has opened a construct without case constructs, or none
  have plain : ∀ {f : Frame} {gs : List Frame}, openFrame d (caseTargets b.term) b.merge fs = f :: gs → l ∉ f.cases →
      Nest prog (.step d l) (f :: gs) := by
    intro f gs hf hn
    rw [hf] at hc
    have hd : ∀ {f : Frame} {gs}, f.header = d → f.cases = [] → (∀ c it, f.cont = some (c, it) → it = d) →
        Chain prog (f :: gs) → Nest prog (.step d l) (f :: gs) := by
      intro f gs h1 h2 h3 hc
      refine ⟨⟨0, _, [], by rw [h1]; rfl, by decide, by simp [h2]⟩, fun c it hi => ?_, hc⟩
      rw [h3 c it hi]; exact ⟨_, [], rfl⟩
    have old : fs = f :: gs → Nest prog (.step d l) (f :: gs) := fun e => (e ▸ h).child (s := [0, _]) rfl
    cases hm : b.merge with
    | none => rw [hm] at hf; exact old hf
    | selectionMerge m =>
      rw [hm] at hf
      simp only [openFrame, List.cons.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine hd rfl ?_ (fun _ _ h => by cases h) hc
      -- the targets of a switch are case constructs
      cases ht : b.term with
      | switch s x cs =>
        rw [ht] at hl hn
        refine absurd ?_ hn
        simp only [caseTargets, List.mem_eraseDups, List.mem_append, List.mem_singleton]
        exact (List.mem_cons.mp hl).symm
      | _ => rfl
    | loopMerge m c =>
      rw [hm] at hf
      cases fs with
      | nil =>
        simp only [openFrame, List.cons.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact hd rfl rfl (fun _ _ h => by cases h; rfl) hc
      | cons g fs =>
        simp only [openFrame] at hf
        split at hf
        · simp only [List.cons.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact ⟨Frame.Has.child (s := [0, _]) h.1 rfl, fun _ _ h => by cases h; exact ⟨_, [], rfl⟩, hc⟩
        · simp only [List.cons.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact hd rfl rfl (fun _ _ h => by cases h; rfl) hc
  unfold branchTo
  cases hr : reconverge l (openFrame d (caseTargets b.term) b.merge fs) with
  | some r => exact reconverge_nest hc hr
  | none =>
    simp only [Option.getD_none]
    cases hf : openFrame d (caseTargets b.term) b.merge fs with
    | nil => trivial
    | cons f gs =>
      simp only [advance]
      split
      · rename_i hlf
        rw [hf] at hc
        obtain ⟨h1, h2⟩ := after_sorted hc.1.2 hlf
        exact ⟨⟨0, _, [], rfl, by decide, fun x hx => ⟨rfl, h2 x hx⟩⟩, fun _ _ h => (by cases h),
          ⟨fun _ _ h => (by cases h), h1⟩, hc.2⟩
      · rename_i hlf
        exact plain hf hlf

#leanspv_verify_axioms mayReach_key
#leanspv_verify_axioms branchTo_nest

end LeanSpv.Simt
