import LeanSpv.Sbpf.Lower

/-!
# Structured statements as sBPF programs (`LeanSpv.Sbpf.Structured`)

`SbpfStmt.toProg` lays out sequences, conditionals and loops as basic blocks with the merge annotations SPIR-V asks
for. Only code and guards cost compute units; the blocks that merge and loop constructs add are free.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

/-- Some instructions and a comparison. The guard holds if the comparison gives `taken`. -/
structure SbpfGuard where
  pre   : List SbpfInsn := []
  cond  : SbpfCond
  dst   : SbpfReg
  src   : SbpfSrc
  taken : Bool := true
  cost  : Nat := pre.length + 1
  deriving DecidableEq, Repr, Inhabited

inductive SbpfStmt where
  | code (is : List SbpfInsn) (cost : Nat := is.length)
  | seq (a b : SbpfStmt)
  | ite (g : SbpfGuard) (a b : SbpfStmt)
  /-- `while g { body }` -/
  | loop (g : SbpfGuard) (body : SbpfStmt)
  /-- `do { body } while g` -/
  | doWhile (body : SbpfStmt) (g : SbpfGuard)
  deriving DecidableEq, Repr, Inhabited

/-- Labels are numbers here. -/
def lab (n : Nat) : Id := .ofNat n

/-- Go to `yes` if the guard holds and to `no` otherwise. -/
def SbpfGuard.term (g : SbpfGuard) (yes no : Nat) : SbpfTerm :=
  if g.taken then .br g.cond g.dst g.src (lab yes) (lab no) else .br g.cond g.dst g.src (lab no) (lab yes)

namespace SbpfStmt

/-- Labels a statement needs besides that of its first block. -/
def size : SbpfStmt → Nat
  | code .. => 0
  | seq a b => 1 + a.size + b.size
  | ite _ a b => 3 + a.size + b.size
  | loop _ b => 4 + b.size
  | doWhile b _ => 4 + b.size

/-- Instructions of a statement, without comparisons. -/
def insns : SbpfStmt → Nat
  | code is _ => is.length
  | seq a b => a.insns + b.insns
  | ite g a b => g.pre.length + a.insns + b.insns
  | loop g b => g.pre.length + b.insns
  | doWhile b g => g.pre.length + b.insns

/-- The `hops` of the first block, if the statement continues at a block with `h`. -/
def hops : SbpfStmt → Nat → Nat
  | code _ c, h => if c = 0 then h + 1 else 0
  | seq a b, h => a.hops (b.hops h)
  | ite g a b, h => if g.cost = 0 then max (a.hops (h + 1)) (b.hops (h + 1)) + 1 else 0
  | loop g b, h => (if g.cost = 0 then max (b.hops 0) (h + 1) + 1 else 0) + 1
  | doWhile b _, _ => b.hops 0 + 2

/-- Blocks of a statement that starts at label `l` and continues at `next`, whose `hops` are `h`; the labels from `n` on
are unused. -/
def blocks : SbpfStmt → (l next h n : Nat) → List SbpfBlock
  | code is c, l, next, h, _ => [{ label := lab l, body := is, term := .jmp (lab next), cost := c, hops := (code is c).hops h }]
  | seq a b, l, next, h, n => a.blocks l n (b.hops h) (n + 1) ++ b.blocks n next h (n + 1 + a.size)
  | ite g a b, l, next, h, n =>
    { label := lab l, merge := .selectionMerge (lab (n + 2)), body := g.pre, term := g.term n (n + 1), cost := g.cost
      hops := (ite g a b).hops h } ::
      (a.blocks n (n + 2) (h + 1) (n + 3) ++ (b.blocks (n + 1) (n + 2) (h + 1) (n + 3 + a.size) ++
        [{ label := lab (n + 2), term := .jmp (lab next), cost := 0, hops := h + 1 }]))
  | loop g b, l, next, h, n =>
    let top := if g.cost = 0 then max (b.hops 0) (h + 1) + 1 else 0
    { label := lab l, term := .jmp (lab n), cost := 0, hops := top + 1 } ::
      { label := lab n, merge := .loopMerge (lab (n + 3)) (lab (n + 2)), body := g.pre, term := g.term (n + 1) (n + 3)
        cost := g.cost, hops := top } ::
      (b.blocks (n + 1) (n + 2) (top + 1) (n + 4) ++
        [{ label := lab (n + 2), term := .jmp (lab n), cost := 0, hops := top + 1 },
          { label := lab (n + 3), term := .jmp (lab next), cost := 0, hops := h + 1 }])
  | doWhile b g, l, next, h, n =>
    { label := lab l, term := .jmp (lab n), cost := 0, hops := b.hops 0 + 2 } ::
      { label := lab n, merge := .loopMerge (lab (n + 3)) (lab (n + 2)), term := .jmp (lab (n + 1)), cost := 0
        hops := b.hops 0 + 1 } ::
      (b.blocks (n + 1) (n + 2) 0 (n + 4) ++
        [{ label := lab (n + 2), body := g.pre, term := g.term n (n + 3), cost := g.cost },
          { label := lab (n + 3), term := .jmp (lab next), cost := 0, hops := h + 1 }])

/-- The statement, followed by an exit. -/
def toProg (s : SbpfStmt) (memWords : Nat) (memBase : BitVec 64 := 0x200000000) (exitCost : Nat := 1)
    (spillWords : Nat := 0) : SbpfCfgProg :=
  { blocks := s.blocks 1 2 0 3 ++ [{ label := lab 2, term := .exit, cost := exitCost }], memWords, memBase, spillWords }

/-- Does every way through the statement cost something? -/
def paid : SbpfStmt → Bool
  | code _ c => c != 0
  | seq a b => a.paid || b.paid
  | ite g a b => g.cost != 0 || (a.paid && b.paid)
  | loop g _ => g.cost != 0
  | doWhile .. => true

/-- No loop is free, and costs fit into 64 bits. -/
def ok : SbpfStmt → Bool
  | code _ c => decide (c < 2 ^ 64)
  | seq a b => a.ok && b.ok
  | ite g a b => decide (g.cost < 2 ^ 64) && a.ok && b.ok
  | loop g b => decide (g.cost < 2 ^ 64) && b.ok && (g.cost != 0 || b.paid)
  | doWhile b g => decide (g.cost < 2 ^ 64) && b.ok && g.cost != 0

/-! ## Labels -/

/-- The labels of the blocks, as numbers. -/
def labels : SbpfStmt → (l n : Nat) → List Nat
  | code .., l, _ => [l]
  | seq a b, l, n => a.labels l (n + 1) ++ b.labels n (n + 1 + a.size)
  | ite _ a b, l, n => l :: (a.labels n (n + 3) ++ (b.labels (n + 1) (n + 3 + a.size) ++ [n + 2]))
  | loop _ b, l, n => l :: n :: (b.labels (n + 1) (n + 4) ++ [n + 2, n + 3])
  | doWhile b _, l, n => l :: n :: (b.labels (n + 1) (n + 4) ++ [n + 2, n + 3])

theorem blocks_labels : ∀ (s : SbpfStmt) (l next h n : Nat), (s.blocks l next h n).map (·.label) = (s.labels l n).map lab
  | code .., _, _, _, _ => rfl
  | seq a b, l, next, h, n => by simp only [blocks, labels, List.map_append, blocks_labels a, blocks_labels b]
  | ite g a b, l, next, h, n => by
    simp only [blocks, labels, List.map_append, List.map_cons, List.map_nil, blocks_labels a, blocks_labels b]
  | loop g b, l, next, h, n => by
    simp only [blocks, labels, List.map_append, List.map_cons, List.map_nil, blocks_labels b]
  | doWhile b g, l, next, h, n => by
    simp only [blocks, labels, List.map_append, List.map_cons, List.map_nil, blocks_labels b]

theorem labels_mem : ∀ (s : SbpfStmt) {l n x : Nat}, x ∈ s.labels l n → x = l ∨ (n ≤ x ∧ x < n + s.size)
  | code .., l, n, x, h => by simp only [labels, List.mem_singleton] at h; exact .inl h
  | seq a b, l, n, x, h => by
    simp only [labels, List.mem_append, size] at h ⊢
    rcases h with h | h
    · have := labels_mem a h; omega
    · have := labels_mem b h; omega
  | ite g a b, l, n, x, h => by
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, size] at h ⊢
    rcases h with h | h | h | h
    · exact .inl h
    · have := labels_mem a h; omega
    · have := labels_mem b h; omega
    · omega
  | loop g b, l, n, x, h => by
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, size] at h ⊢
    rcases h with h | h | h | h | h
    · exact .inl h
    · omega
    · have := labels_mem b h; omega
    · omega
    · omega
  | doWhile b g, l, n, x, h => by
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, size] at h ⊢
    rcases h with h | h | h | h | h
    · exact .inl h
    · omega
    · have := labels_mem b h; omega
    · omega
    · omega

/-- The first label is that of a block. -/
theorem first_mem (s : SbpfStmt) (l n : Nat) : l ∈ s.labels l n := by
  induction s generalizing l n with
  | seq a b iha _ => simp only [labels, List.mem_append]; exact .inl (iha l _)
  | _ => simp [labels]

theorem labels_nodup : ∀ (s : SbpfStmt) {l n : Nat}, l < n → (s.labels l n).Nodup
  | code .., l, n, _ => by simp [labels]
  | seq a b, l, n, h => by
    refine List.nodup_append.mpr ⟨labels_nodup a (by omega), labels_nodup b (by omega), fun x hx y hy e => ?_⟩
    have := labels_mem a hx; have := labels_mem b hy; omega
  | ite g a b, l, n, h => by
    refine List.nodup_cons.mpr ⟨fun hx => ?_, List.nodup_append.mpr ⟨labels_nodup a (by omega),
      List.nodup_append.mpr ⟨labels_nodup b (by omega), by simp, fun x hx y hy e => ?_⟩, fun x hx y hy e => ?_⟩⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · have := labels_mem a hx; omega
      · have := labels_mem b hx; omega
      · omega
    · have := labels_mem b hx; simp only [List.mem_singleton] at hy; omega
    · have := labels_mem a hx
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · have := labels_mem b hy; omega
      · omega
  | loop g b, l, n, h | doWhile b g, l, n, h => by
    refine List.nodup_cons.mpr ⟨fun hx => ?_, List.nodup_cons.mpr ⟨fun hx => ?_, List.nodup_append.mpr
      ⟨labels_nodup b (by omega), by simp, fun x hx y hy e => ?_⟩⟩⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx | hx
      · omega
      · have := labels_mem b hx; omega
      · omega
      · omega
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx
      · have := labels_mem b hx; omega
      · omega
      · omega
    · have := labels_mem b hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega

theorem labels_length : ∀ (s : SbpfStmt) (l n : Nat), (s.labels l n).length = s.size + 1
  | code .., _, _ => rfl
  | seq a b, l, n => by simp only [labels, List.length_append, labels_length a, labels_length b, size]; omega
  | ite g a b, l, n => by
    simp only [labels, List.length_append, List.length_cons, List.length_nil, labels_length a, labels_length b, size]; omega
  | loop g b, l, n | doWhile b g, l, n => by
    simp only [labels, List.length_append, List.length_cons, List.length_nil, labels_length b, size]; omega

/-! ## Branches, hops and costs -/

theorem guard_succs (g : SbpfGuard) (a b : Nat) {t : Id} (h : t ∈ (g.term a b).shape.succs) : t = lab a ∨ t = lab b := by
  unfold SbpfGuard.term at h
  split at h <;> simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_cons, List.not_mem_nil, or_false] at h
  · exact h
  · exact h.symm

/-- Branches go to blocks of the statement other than the first, or to `next`. -/
theorem blocks_targets : ∀ (s : SbpfStmt) {l next h n : Nat}, ∀ b ∈ s.blocks l next h n, ∀ t ∈ b.term.shape.succs,
    ∃ x, t = lab x ∧ ((x ∈ s.labels l n ∧ n ≤ x) ∨ x = next)
  | code .., l, next, h, n, b, hb, t, ht => by
    simp only [blocks, List.mem_singleton] at hb; subst hb
    simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
    exact ⟨next, ht, .inr rfl⟩
  | seq a c, l, next, h, n, b, hb, t, ht => by
    simp only [blocks, List.mem_append] at hb
    simp only [labels, List.mem_append]
    rcases hb with hb | hb
    · obtain ⟨x, h1, h2 | h2⟩ := blocks_targets a b hb t ht
      · exact ⟨x, h1, .inl ⟨.inl h2.1, by omega⟩⟩
      · exact ⟨x, h1, .inl ⟨.inr (h2 ▸ first_mem c _ _), by omega⟩⟩
    · obtain ⟨x, h1, h2 | h2⟩ := blocks_targets c b hb t ht
      · exact ⟨x, h1, .inl ⟨.inr h2.1, by omega⟩⟩
      · exact ⟨x, h1, .inr h2⟩
  | ite g a c, l, next, h, n, b, hb, t, ht => by
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hb with rfl | hb | hb | rfl
    · rcases guard_succs _ _ _ ht with h1 | h1
      · exact ⟨_, h1, .inl ⟨.inr (.inl (first_mem a _ _)), by omega⟩⟩
      · exact ⟨_, h1, .inl ⟨.inr (.inr (.inl (first_mem c _ _))), by omega⟩⟩
    · obtain ⟨x, h1, h2 | h2⟩ := blocks_targets a b hb t ht
      · exact ⟨x, h1, .inl ⟨.inr (.inl h2.1), by omega⟩⟩
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inr h2)), by omega⟩⟩
    · obtain ⟨x, h1, h2 | h2⟩ := blocks_targets c b hb t ht
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inl h2.1)), by omega⟩⟩
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inr h2)), by omega⟩⟩
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨next, ht, .inr rfl⟩
  | loop g c, l, next, h, n, b, hb, t, ht => by
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hb with rfl | rfl | hb | rfl | rfl
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨n, ht, .inl ⟨.inr (.inl rfl), Nat.le_refl _⟩⟩
    · rcases guard_succs _ _ _ ht with h1 | h1
      · exact ⟨_, h1, .inl ⟨.inr (.inr (.inl (first_mem c _ _))), by omega⟩⟩
      · exact ⟨_, h1, .inl ⟨.inr (.inr (.inr (.inr rfl))), by omega⟩⟩
    · obtain ⟨x, h1, h2 | h2⟩ := blocks_targets c b hb t ht
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inl h2.1)), by omega⟩⟩
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inr (.inl h2))), by omega⟩⟩
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨n, ht, .inl ⟨.inr (.inl rfl), Nat.le_refl _⟩⟩
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨next, ht, .inr rfl⟩
  | doWhile c g, l, next, h, n, b, hb, t, ht => by
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hb with rfl | rfl | hb | rfl | rfl
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨n, ht, .inl ⟨.inr (.inl rfl), Nat.le_refl _⟩⟩
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨_, ht, .inl ⟨.inr (.inr (.inl (first_mem c _ _))), by omega⟩⟩
    · obtain ⟨x, h1, h2 | h2⟩ := blocks_targets c b hb t ht
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inl h2.1)), by omega⟩⟩
      · exact ⟨x, h1, .inl ⟨.inr (.inr (.inr (.inl h2))), by omega⟩⟩
    · rcases guard_succs _ _ _ ht with h1 | h1
      · exact ⟨_, h1, .inl ⟨.inr (.inl rfl), Nat.le_refl _⟩⟩
      · exact ⟨_, h1, .inl ⟨.inr (.inr (.inr (.inr rfl))), by omega⟩⟩
    · simp only [SbpfTerm.shape, Cfg.Term.succs, List.mem_singleton] at ht
      exact ⟨next, ht, .inr rfl⟩

theorem blocks_costs : ∀ (s : SbpfStmt) {l next h n : Nat}, s.ok = true → ∀ b ∈ s.blocks l next h n, b.cost < 2 ^ 64
  | code .., l, next, h, n, hk, b, hb => by
    simp only [blocks, List.mem_singleton] at hb; subst hb; simpa [ok] using hk
  | seq a c, l, next, h, n, hk, b, hb => by
    simp only [ok, Bool.and_eq_true] at hk
    simp only [blocks, List.mem_append] at hb
    exact hb.elim (blocks_costs a hk.1 b) (blocks_costs c hk.2 b)
  | ite g a c, l, next, h, n, hk, b, hb => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hb | hb | rfl
    · exact hk.1.1
    · exact blocks_costs a hk.1.2 b hb
    · exact blocks_costs c hk.2 b hb
    · exact Nat.two_pow_pos 64
  | loop g c, l, next, h, n, hk, b, hb => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | hb | rfl | rfl
    · exact Nat.two_pow_pos 64
    · exact hk.1.1
    · exact blocks_costs c hk.1.2 b hb
    · exact Nat.two_pow_pos 64
    · exact Nat.two_pow_pos 64
  | doWhile c g, l, next, h, n, hk, b, hb => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | hb | rfl | rfl
    · exact Nat.two_pow_pos 64
    · exact Nat.two_pow_pos 64
    · exact blocks_costs c hk.1.2 b hb
    · exact hk.1.1
    · exact Nat.two_pow_pos 64

/-- The `hops` of a statement that costs something do not depend on what follows. -/
theorem hops_paid : ∀ (s : SbpfStmt), s.paid = true → ∀ h h', s.hops h = s.hops h'
  | code _ c, hp, h, h' => by
    have : c ≠ 0 := by simpa [paid] using hp
    simp only [hops, this, ite_false]
  | seq a b, hp, h, h' => by
    simp only [paid, Bool.or_eq_true] at hp
    simp only [hops]
    rcases hp with hp | hp
    · exact hops_paid a hp _ _
    · rw [hops_paid b hp h h']
  | ite g a b, hp, h, h' => by
    simp only [paid, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true] at hp
    simp only [hops]
    split
    · rename_i h0
      rcases hp with hp | hp
      · exact absurd h0 hp
      · rw [hops_paid a hp.1 (h + 1) (h' + 1), hops_paid b hp.2 (h + 1) (h' + 1)]
    · rfl
  | loop g b, hp, h, h' => by
    have : g.cost ≠ 0 := by simpa [paid] using hp
    simp only [hops, this, ite_false]
  | doWhile b g, _, _, _ => rfl

/-- The blocks are found in the program under their labels. -/
def Placed (p : SbpfCfgProg) (bs : List SbpfBlock) : Prop := ∀ b ∈ bs, p.block? b.label = some b

theorem Placed.hops {p : SbpfCfgProg} : ∀ (s : SbpfStmt) {l next h n : Nat}, Placed p (s.blocks l next h n) →
    p.hopsAt (lab l) = s.hops h
  | code .., l, next, h, n, hp => SbpfCfgProg.block_hops (hp _ (by simp [blocks]; rfl))
  | seq a b, l, next, h, n, hp => Placed.hops a fun x hx => hp x (by simp only [blocks, List.mem_append]; exact .inl hx)
  | ite g a b, l, next, h, n, hp => SbpfCfgProg.block_hops (hp _ (by simp only [blocks]; exact List.mem_cons_self ..))
  | loop g b, l, next, h, n, hp => SbpfCfgProg.block_hops (hp _ (by simp only [blocks]; exact List.mem_cons_self ..))
  | doWhile b g, l, next, h, n, hp => SbpfCfgProg.block_hops (hp _ (by simp only [blocks]; exact List.mem_cons_self ..))

end SbpfStmt

end LeanSpv.Sbpf
