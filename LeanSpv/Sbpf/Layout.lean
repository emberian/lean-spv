import LeanSpv.Sbpf.Structured

/-!
# Laid out statements are runnable (`LeanSpv.Sbpf.Layout`)

`SbpfStmt.toProg_runnable`: the blocks of a statement whose loops are not free satisfy every condition of the compiler
(`SbpfCfgProg.Runnable`), as soon as its ids fit into 32 bits. The work is in `exits`: `drainTable` finds the distances
to an exit by relaxation, and `exits_of_paths` shows that it does so whenever each block has a path to an exit that is
no longer than the number of blocks.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

/-! ## Distances -/

/-- A path of `k` branches from `l` to a block that exits. -/
inductive Path (p : SbpfCfgProg) : Id → Nat → Prop where
  | exit {b : SbpfBlock} : b ∈ p.blocks → b.term = .exit → Path p b.label 0
  | step {b : SbpfBlock} {t : Id} {k : Nat} : b ∈ p.blocks → t ∈ b.term.shape.succs → Path p t k → Path p b.label (k + 1)

/-- `k` rounds of relaxation. -/
def rounds (p : SbpfCfgProg) : Nat → DrainTable
  | 0 => p.blocks.map fun b => (b.label, p.blocks.length)
  | k + 1 => relax p (rounds p k)

theorem relaxN_eq (p : SbpfCfgProg) : ∀ (n k : Nat), ∃ m, relaxN p n (rounds p k) = rounds p m ∧
    (m = k + n ∨ relax p (rounds p m) = rounds p m)
  | 0, k => ⟨k, rfl, .inl rfl⟩
  | n + 1, k => by
    simp only [relaxN, DrainTable.force_eq]
    split
    · rename_i h; exact ⟨k, rfl, .inr h⟩
    · obtain ⟨m, h1, h2⟩ := relaxN_eq p n (k + 1)
      exact ⟨m, h1, h2.imp_left (by omega)⟩

section
variable {p : SbpfCfgProg} (hn : (p.blocks.map (·.label)).Nodup)
include hn

theorem dist_map {f : SbpfBlock → Nat} {b : SbpfBlock} (hb : b ∈ p.blocks) :
    DrainTable.dist (p.blocks.map fun b => (b.label, f b)) b.label = f b := by
  unfold DrainTable.dist
  revert hb hn
  generalize p.blocks = bs
  induction bs with
  | nil => intro _ hb; cases hb
  | cons c cs ih =>
    intro hn hb
    simp only [List.map_cons, List.nodup_cons, List.lookup_cons] at hn ⊢
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · have : (b.label == c.label) = false := by
        rw [beq_eq_false_iff_ne]; intro e; exact hn.1 (e ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      rw [this]; exact ih hn.2 hb

theorem label_inj {a b : SbpfBlock} (ha : a ∈ p.blocks) (hb : b ∈ p.blocks) (h : a.label = b.label) : a = b := by
  revert ha hb hn
  generalize p.blocks = bs
  induction bs with
  | nil => intro _ ha; cases ha
  | cons c cs ih =>
    intro hn ha hb
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with e | ha
    · rcases List.mem_cons.mp hb with e' | hb
      · rw [e, e']
      · exact absurd (e ▸ h ▸ List.mem_map.mpr ⟨b, hb, rfl⟩) hn.1
    · rcases List.mem_cons.mp hb with e' | hb
      · exact absurd (e' ▸ h ▸ List.mem_map.mpr ⟨a, ha, rfl⟩) hn.1
      · exact ih hn.2 ha hb

/-- The relaxed distance of a block. -/
theorem dist_succ {b : SbpfBlock} (hb : b ∈ p.blocks) (k : Nat) : (rounds p (k + 1)).dist b.label = match b.term with
    | .exit => 0
    | .jmp l => (rounds p k).dist l + 1
    | .br _ _ _ l m => min ((rounds p k).dist l) ((rounds p k).dist m) + 1 := dist_map hn hb

/-- A path of `j < k` branches is found in `k` rounds. -/
theorem dist_le_path {l : Id} {j : Nat} (h : Path p l j) : ∀ {k : Nat}, j < k → (rounds p k).dist l ≤ j := by
  induction h with
  | exit hb ht => intro k hk; obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rw [dist_succ hn hb, ht]; exact Nat.zero_le _
  | @step b t j hb ht _ ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := ih (k := k) (by omega)
    rw [dist_succ hn hb]
    cases hterm : b.term <;> rw [hterm] at ht <;> simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_cons, List.not_mem_nil, or_false] at ht
    · subst ht; simp only; omega
    · simp only
      rcases ht with rfl | rfl
      · exact Nat.succ_le_succ (Nat.le_trans (Nat.min_le_left _ _) this)
      · exact Nat.succ_le_succ (Nat.le_trans (Nat.min_le_right _ _) this)

variable (ht : ∀ b ∈ p.blocks, ∀ l ∈ b.term.shape.succs, l ∈ p.blocks.map (·.label))
include ht

/-- A distance below the number of blocks is the length of a path, found in time. -/
theorem path_of_dist : ∀ {k : Nat} {b : SbpfBlock}, b ∈ p.blocks → (rounds p k).dist b.label < p.blocks.length →
    Path p b.label ((rounds p k).dist b.label) ∧ (rounds p k).dist b.label < k
  | 0, b, hb, h => by
    have e : (rounds p 0).dist b.label = p.blocks.length := dist_map (f := fun _ => p.blocks.length) hn hb
    omega
  | k + 1, b, hb, h => by
    rw [dist_succ hn hb] at h ⊢
    have go : ∀ {l : Id}, l ∈ b.term.shape.succs → (rounds p k).dist l < p.blocks.length →
        Path p b.label ((rounds p k).dist l + 1) ∧ (rounds p k).dist l + 1 < k + 1 := by
      intro l hl hlt
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (ht b hb l hl)
      obtain ⟨h1, h2⟩ := path_of_dist hc hlt
      exact ⟨.step hb hl h1, by omega⟩
    cases hterm : b.term with
    | exit => exact ⟨.exit hb hterm, Nat.succ_pos _⟩
    | jmp l =>
      rw [hterm] at h
      exact go (by simp [hterm, SbpfTerm.shape, Cfg.Term.succs]) (by simp only at h; omega)
    | br c d s l m =>
      rw [hterm] at h
      simp only at h ⊢
      rcases Nat.le_total ((rounds p k).dist l) ((rounds p k).dist m) with hle | hle
      · rw [Nat.min_eq_left hle] at h ⊢
        exact go (by simp [hterm, SbpfTerm.shape, Cfg.Term.succs]) (by omega)
      · rw [Nat.min_eq_right hle] at h ⊢
        exact go (by simp [hterm, SbpfTerm.shape, Cfg.Term.succs]) (by omega)

/-- **Relaxation finds the way out**, if every block has a path shorter than the number of blocks. -/
theorem exits_of_paths (hp : ∀ b ∈ p.blocks, ∃ k, k < p.blocks.length ∧ Path p b.label k) :
    ∀ b ∈ p.blocks, ∀ l, (drainTable p).drain b.term = some l → (drainTable p).dist l < (drainTable p).dist b.label := by
  -- after as many rounds as there are blocks, one more changes nothing
  have fix : ∀ m, p.blocks.length ≤ m → ∀ b ∈ p.blocks, (rounds p (m + 1)).dist b.label = (rounds p m).dist b.label := by
    intro m hm b hb
    obtain ⟨j, hj, hpath⟩ := hp b hb
    have h1 := dist_le_path hn hpath (k := m) (by omega)
    have h2 := dist_le_path hn hpath (k := m + 1) (by omega)
    obtain ⟨p1, l1⟩ := path_of_dist hn ht hb (k := m) (by omega)
    obtain ⟨p2, l2⟩ := path_of_dist hn ht hb (k := m + 1) (by omega)
    have h3 := dist_le_path hn p1 (k := m + 1) (by omega)
    have h4 := dist_le_path hn p2 (k := m) (by omega)
    omega
  obtain ⟨m, hm, hm'⟩ := relaxN_eq p p.blocks.length 0
  have ed : drainTable p = rounds p m := hm
  have hfix : ∀ b ∈ p.blocks, (rounds p (m + 1)).dist b.label = (rounds p m).dist b.label := by
    rcases hm' with h | h
    · exact fix m (by omega)
    · intro b _; exact congrArg (fun t => DrainTable.dist t b.label) h
  intro b hb l hl
  rw [ed] at hl ⊢
  have h := hfix b hb
  rw [dist_succ hn hb] at h
  cases hterm : b.term with
  | exit => rw [hterm] at hl; cases hl
  | jmp t => rw [hterm] at hl h; cases hl; simp only at h; omega
  | br c d s t f =>
    rw [hterm] at hl h
    simp only [DrainTable.drain, DrainTable.first, decide_eq_true_eq, Option.some.injEq] at hl
    simp only at h
    split at hl <;> subst hl <;> omega

end

/-! ## Statements -/

namespace SbpfStmt

variable {p : SbpfCfgProg}

theorem guard_yes (g : SbpfGuard) (a b : Nat) : lab a ∈ (g.term a b).shape.succs ∧ lab b ∈ (g.term a b).shape.succs := by
  unfold SbpfGuard.term; split <;> simp [SbpfTerm.shape, Cfg.Term.succs]

theorem jmp_step {b : SbpfBlock} (hb : b ∈ p.blocks) {t : Id} (h : b.term = .jmp t) {k : Nat} (hp : Path p t k) :
    Path p b.label (k + 1) := .step hb (by simp [h, SbpfTerm.shape, Cfg.Term.succs]) hp

/-- From each block of a statement there is a path on, through no more blocks than the statement has. -/
theorem paths : ∀ (s : SbpfStmt) {l next h n k : Nat}, (∀ b ∈ s.blocks l next h n, b ∈ p.blocks) → Path p (lab next) k →
    ∀ x ∈ s.labels l n, ∃ j, j ≤ k + s.size + 1 ∧ Path p (lab x) j
  | code is c, l, next, h, n, k, hb, hp, x, hx => by
    simp only [labels, List.mem_singleton] at hx; subst hx
    exact ⟨k + 1, by simp [size], jmp_step (hb _ (List.mem_singleton_self _)) rfl hp⟩
  | seq a b, l, next, h, n, k, hb, hp, x, hx => by
    simp only [blocks, List.mem_append] at hb
    simp only [labels, List.mem_append] at hx
    have pb := paths b (fun y hy => hb y (.inr hy)) hp
    obtain ⟨j, hj, pj⟩ := pb n (first_mem b _ _)
    simp only [size]
    rcases hx with hx | hx
    · obtain ⟨i, hi, pi⟩ := paths a (fun y hy => hb y (.inl hy)) pj x hx
      exact ⟨i, by omega, pi⟩
    · obtain ⟨i, hi, pi⟩ := pb x hx
      exact ⟨i, by omega, pi⟩
  | ite g a b, l, next, h, n, k, hb, hp, x, hx => by
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have pm : Path p (lab (n + 2)) (k + 1) := jmp_step (hb _ (.inr (.inr (.inr rfl)))) rfl hp
    have pa := paths a (fun y hy => hb y (.inr (.inl hy))) pm
    have pb := paths b (fun y hy => hb y (.inr (.inr (.inl hy)))) pm
    simp only [size]
    rcases hx with rfl | hx | hx | rfl
    · obtain ⟨j, hj, pj⟩ := pa n (first_mem a _ _)
      exact ⟨j + 1, by omega, .step (hb _ (.inl rfl)) (guard_yes g _ _).1 pj⟩
    · obtain ⟨j, hj, pj⟩ := pa x hx; exact ⟨j, by omega, pj⟩
    · obtain ⟨j, hj, pj⟩ := pb x hx; exact ⟨j, by omega, pj⟩
    · exact ⟨_, by omega, pm⟩
  | loop g b, l, next, h, n, k, hb, hp, x, hx => by
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have pm : Path p (lab (n + 3)) (k + 1) := jmp_step (hb _ (.inr (.inr (.inr (.inr rfl))))) rfl hp
    have ph : Path p (lab n) (k + 2) := .step (hb _ (.inr (.inl rfl))) (guard_yes g _ _).2 pm
    have pc : Path p (lab (n + 2)) (k + 3) := jmp_step (hb _ (.inr (.inr (.inr (.inl rfl))))) rfl ph
    simp only [size]
    rcases hx with rfl | rfl | hx | rfl | rfl
    · exact ⟨k + 3, by omega, jmp_step (hb _ (.inl rfl)) rfl ph⟩
    · exact ⟨_, by omega, ph⟩
    · obtain ⟨j, hj, pj⟩ := paths b (fun y hy => hb y (.inr (.inr (.inl hy)))) pc x hx; exact ⟨j, by omega, pj⟩
    · exact ⟨_, by omega, pc⟩
    · exact ⟨_, by omega, pm⟩
  | doWhile b g, l, next, h, n, k, hb, hp, x, hx => by
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have pm : Path p (lab (n + 3)) (k + 1) := jmp_step (hb _ (.inr (.inr (.inr (.inr rfl))))) rfl hp
    have pc : Path p (lab (n + 2)) (k + 2) := .step (hb _ (.inr (.inr (.inr (.inl rfl))))) (guard_yes g _ _).2 pm
    have pb := paths b (fun y hy => hb y (.inr (.inr (.inl hy)))) pc
    obtain ⟨j, hj, pj⟩ := pb (n + 1) (first_mem b _ _)
    have ph : Path p (lab n) (j + 1) := jmp_step (hb _ (.inr (.inl rfl))) rfl pj
    simp only [size]
    rcases hx with rfl | rfl | hx | rfl | rfl
    · exact ⟨j + 2, by omega, jmp_step (hb _ (.inl rfl)) rfl ph⟩
    · exact ⟨_, by omega, ph⟩
    · obtain ⟨i, hi, pi⟩ := pb x hx; exact ⟨i, by omega, pi⟩
    · exact ⟨_, by omega, pc⟩
    · exact ⟨_, by omega, pm⟩

/-- Free blocks lead to blocks with fewer `hops`. -/
theorem progress : ∀ (s : SbpfStmt) {l next h n : Nat}, s.ok = true → Placed p (s.blocks l next h n) →
    p.hopsAt (lab next) = h → ∀ b ∈ s.blocks l next h n, b.cost = 0 → ∀ t ∈ b.term.shape.succs, p.hopsAt t < b.hops
  | code is c, l, next, h, n, _, _, hh, b, hb, h0, t, ht => by
    simp only [blocks, List.mem_singleton] at hb; subst hb
    simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
    simp only at h0; subst ht h0
    simp [hh, hops]
  | seq a c, l, next, h, n, hk, hpl, hh, b, hb, h0, t, ht => by
    simp only [ok, Bool.and_eq_true] at hk
    simp only [blocks] at hpl hb
    have pa : Placed p (a.blocks l n (c.hops h) (n + 1)) := fun x hx => hpl x (List.mem_append_left _ hx)
    have pc : Placed p (c.blocks n next h (n + 1 + a.size)) := fun x hx => hpl x (List.mem_append_right _ hx)
    rcases List.mem_append.mp hb with hb | hb
    · exact progress a hk.1 pa (pc.hops c) b hb h0 t ht
    · exact progress c hk.2 pc hh b hb h0 t ht
  | ite g a c, l, next, h, n, hk, hpl, hh, b, hb, h0, t, ht => by
    simp only [ok, Bool.and_eq_true] at hk
    simp only [blocks] at hpl hb
    have pa : Placed p (a.blocks n (n + 2) (h + 1) (n + 3)) := fun x hx => hpl x (by simp [hx])
    have pc : Placed p (c.blocks (n + 1) (n + 2) (h + 1) (n + 3 + a.size)) := fun x hx => hpl x (by simp [hx])
    have hm : p.hopsAt (lab (n + 2)) = h + 1 := SbpfCfgProg.block_hops (hpl { label := lab (n + 2), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hb | hb | rfl
    · simp only at h0 ⊢
      simp only [hops, h0, ite_true]
      rcases guard_succs _ _ _ ht with rfl | rfl
      · rw [pa.hops a]; omega
      · rw [pc.hops c]; omega
    · exact progress a hk.1.2 pa hm b hb h0 t ht
    · exact progress c hk.2 pc hm b hb h0 t ht
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [hh]; exact Nat.lt_succ_self _
  | loop g c, l, next, h, n, hk, hpl, hh, b, hb, h0, t, ht => by
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hk
    simp only [blocks] at hpl hb
    generalize htop : (if g.cost = 0 then max (c.hops 0) (h + 1) + 1 else 0) = top at hpl hb
    have pc : Placed p (c.blocks (n + 1) (n + 2) (top + 1) (n + 4)) := fun x hx => hpl x (by simp [hx])
    have h1 : p.hopsAt (lab n) = top := SbpfCfgProg.block_hops (hpl { label := lab n, merge := .loopMerge (lab (n + 3)) (lab (n + 2)), body := g.pre, term := g.term (n + 1) (n + 3), cost := g.cost, hops := top } (by simp))
    have h2 : p.hopsAt (lab (n + 2)) = top + 1 := SbpfCfgProg.block_hops (hpl { label := lab (n + 2), term := .jmp (lab n), cost := 0, hops := top + 1 } (by simp))
    have h3 : p.hopsAt (lab (n + 3)) = h + 1 := SbpfCfgProg.block_hops (hpl { label := lab (n + 3), term := .jmp (lab next), cost := 0, hops := h + 1 } (by simp))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | hb | rfl | rfl
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [h1]; exact Nat.lt_succ_self _
    · simp only at h0 ⊢
      have hpaid := hk.2.resolve_left fun hne => hne h0
      rw [ite_eq_left h0] at htop
      rcases guard_succs _ _ _ ht with rfl | rfl
      · rw [pc.hops c, hops_paid c hpaid _ 0]; omega
      · rw [h3]; omega
    · exact progress c hk.1.2 pc h2 b hb h0 t ht
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [h1]; exact Nat.lt_succ_self _
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [hh]; exact Nat.lt_succ_self _
  | doWhile c g, l, next, h, n, hk, hpl, hh, b, hb, h0, t, ht => by
    simp only [ok, Bool.and_eq_true, bne_iff_ne] at hk
    simp only [blocks] at hpl hb
    have pc : Placed p (c.blocks (n + 1) (n + 2) 0 (n + 4)) := fun x hx => hpl x (by simp [hx])
    have h1 : p.hopsAt (lab n) = c.hops 0 + 1 := SbpfCfgProg.block_hops (hpl { label := lab n, merge := .loopMerge (lab (n + 3)) (lab (n + 2)), term := .jmp (lab (n + 1)), cost := 0, hops := c.hops 0 + 1 } (by simp))
    have h2 : p.hopsAt (lab (n + 2)) = 0 := SbpfCfgProg.block_hops (hpl { label := lab (n + 2), body := g.pre, term := g.term n (n + 3), cost := g.cost } (by simp))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | hb | rfl | rfl
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [h1]; exact Nat.lt_succ_self _
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [pc.hops c]; exact Nat.lt_succ_self _
    · exact progress c hk.1.2 pc h2 b hb h0 t ht
    · exact absurd h0 hk.2
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      subst ht; rw [hh]; exact Nat.lt_succ_self _

/-! ## Whole programs -/

variable {s : SbpfStmt} {w : Nat} {base : BitVec 64} {ec sw : Nat}

theorem toProg_labels : (s.toProg w base ec sw).blocks.map (·.label) = (s.labels 1 3 ++ [2]).map lab := by
  simp only [toProg, List.map_append, blocks_labels, List.map_cons, List.map_nil]

theorem lab_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : lab a = lab b ↔ a = b := by
  rw [lab, lab, ← UInt32.toNat_inj, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem label_lt (h : 3 + s.size ≤ 2 ^ 32) {x : Nat} (hx : x ∈ s.labels 1 3 ++ [2]) : x < 2 ^ 32 := by
  rcases List.mem_append.mp hx with hx | hx
  · have := labels_mem s hx; omega
  · simp only [List.mem_singleton] at hx; omega

theorem toProg_nodup (h : 3 + s.size ≤ 2 ^ 32) : ((s.toProg w base ec sw).blocks.map (·.label)).Nodup := by
  rw [toProg_labels, List.nodup_iff_pairwise_ne, List.pairwise_map]
  have hn : (s.labels 1 3 ++ [2]).Nodup := by
    refine List.nodup_append.mpr ⟨labels_nodup s (by omega), by simp, fun x hx y hy e => ?_⟩
    have := labels_mem s hx; simp only [List.mem_singleton] at hy; omega
  exact hn.imp_of_mem fun {a b} ha hb hab e => hab ((lab_inj (label_lt h ha) (label_lt h hb)).mp e)

/-- Every block is found under its label. -/
theorem toProg_placed (h : 3 + s.size ≤ 2 ^ 32) : Placed (s.toProg w base ec sw) (s.toProg w base ec sw).blocks := by
  intro b hb
  have hn := toProg_nodup (w := w) (base := base) (ec := ec) (sw := sw) h
  cases hf : (s.toProg w base ec sw).block? b.label with
  | none => simpa using List.find?_eq_none.mp hf b hb
  | some c =>
    have hc := List.mem_of_find?_eq_some hf
    have hl : c.label = b.label := by simpa using List.find?_some hf
    rw [label_inj hn hc hb hl]

theorem toProg_entry : (s.toProg w base ec sw).entry = lab 1 := by
  have : ∀ (s : SbpfStmt) (l next h n : Nat) (bs : List SbpfBlock), ((s.blocks l next h n ++ bs).head?.map (·.label)).getD 0 = lab l := by
    intro s
    induction s with
    | seq a b iha _ => intro l next h n bs; simp only [blocks, List.append_assoc]; exact iha _ _ _ _ _
    | _ => intros; rfl
  exact this s _ _ _ _ _

theorem size_le_ids : 3 + s.size ≤ idBound (s.toProg w base ec sw) := by
  have h1 : ∀ bs : List SbpfBlock, bs.length ≤ (bs.map (·.idCount)).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have : 1 ≤ b.idCount := by simp only [SbpfBlock.idCount, stride]; omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h2 := h1 (s.toProg w base ec sw).blocks
  have h3 : (s.toProg w base ec sw).blocks.length = s.size + 2 := by
    rw [← List.length_map (f := (·.label)), toProg_labels, List.length_map, List.length_append, labels_length]; rfl
  simp only [idBound, firstTemp]; omega

/-- **A statement whose loops are not free is runnable**, if the ids of its shader fit into 32 bits. -/
theorem toProg_runnable (hk : s.ok = true) (hc : ec < 2 ^ 64) (hids : idBound (s.toProg w base ec sw) ≤ 2 ^ 32)
    (hw : (s.toProg w base ec sw).fields * 32 < 2 ^ 32) : (s.toProg w base ec sw).Runnable := by
  have hsize := Nat.le_trans (size_le_ids (s := s) (w := w) (base := base) (ec := ec) (sw := sw)) hids
  have hpl := toProg_placed (w := w) (base := base) (ec := ec) (sw := sw) hsize
  have hn := toProg_nodup (w := w) (base := base) (ec := ec) (sw := sw) hsize
  have hmem : ∀ {b}, b ∈ (s.toProg w base ec sw).blocks → b ∈ s.blocks 1 2 0 3 ∨ b = { label := lab 2, term := .exit, cost := ec } := by
    intro b hb; simpa only [toProg, List.mem_append, List.mem_singleton] using hb
  have hs : ∀ b ∈ s.blocks 1 2 0 3, b ∈ (s.toProg w base ec sw).blocks := fun b hb => List.mem_append_left _ hb
  have hexit : ({ label := lab 2, term := .exit, cost := ec } : SbpfBlock) ∈ (s.toProg w base ec sw).blocks :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have htarget : ∀ b ∈ (s.toProg w base ec sw).blocks, ∀ l ∈ b.term.shape.succs,
      l ∈ (s.toProg w base ec sw).blocks.map (·.label) ∧ l ≠ (s.toProg w base ec sw).entry := by
    intro b hb l hl
    rcases hmem hb with hb | rfl
    · obtain ⟨x, rfl, hx⟩ := blocks_targets s b hb l hl
      have hx' : x ∈ s.labels 1 3 ++ [2] ∧ x ≠ 1 := by
        rcases hx with hx | rfl
        · exact ⟨List.mem_append_left _ hx.1, by omega⟩
        · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), by omega⟩
      refine ⟨by rw [toProg_labels]; exact List.mem_map.mpr ⟨x, hx'.1, rfl⟩, ?_⟩
      rw [toProg_entry, ne_eq, lab_inj (label_lt hsize hx'.1) (by decide)]; exact hx'.2
    · simp [SbpfTerm.shape, Cfg.Term.succs] at hl
  refine ⟨?_, hn, htarget, exits_of_paths hn (fun b hb l hl => (htarget b hb l hl).1) fun b hb => ?_, fun b hb h0 t ht => ?_,
    fun b hb => ?_, hids, hw⟩
  · simp [toProg]
  · have hlen : (s.toProg w base ec sw).blocks.length = s.size + 2 := by
      rw [← List.length_map (f := (·.label)), toProg_labels, List.length_map, List.length_append, labels_length]; rfl
    have pe : Path (s.toProg w base ec sw) (lab 2) 0 := .exit hexit rfl
    rcases hmem hb with hb | rfl
    · have : b.label ∈ (s.labels 1 3).map lab := by rw [← blocks_labels s 1 2 0 3]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      obtain ⟨x, hx, hxl⟩ := List.mem_map.mp this
      obtain ⟨j, hj, pj⟩ := paths s hs pe x hx
      exact ⟨j, by omega, hxl ▸ pj⟩
    · exact ⟨0, by omega, pe⟩
  · rcases hmem hb with hb | rfl
    · exact progress s hk (fun x hx => hpl x (hs x hx)) (SbpfCfgProg.block_hops (hpl _ hexit)) b hb h0 t ht
    · simp [SbpfTerm.shape, Cfg.Term.succs] at ht
  · rcases hmem hb with hb | rfl
    · exact blocks_costs s hk b hb
    · exact hc

end SbpfStmt

#leanspv_verify_axioms SbpfStmt.toProg_runnable

end LeanSpv.Sbpf
