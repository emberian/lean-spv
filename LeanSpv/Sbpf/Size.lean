import LeanSpv.Sbpf.StructurizeSound

/-!
# How large the compiled program is (`LeanSpv.Sbpf.Size`)

`structurizeSbpf_ids`: the shader of a program of `n` instructions has at most `1740 * n + 2000` ids. With at most
`2 ^ 20` instructions and `2 ^ 26` words of memory, everything that has to fit into 32 bits does (`runnable_of_bounds`).
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

/-! ## Ids of a structured program -/

theorem src_consts_le (src : SbpfSrc) : src.consts.length ≤ 1 := by cases src <;> simp [SbpfSrc.consts]

theorem insn_consts_le (p : SbpfCfgProg) (i : SbpfInsn) : (i.consts p).length ≤ 8 := by
  cases i with
  | alu w op d src => exact Nat.le_trans (src_consts_le src) (by decide)
  | be w d => cases w <;> simp [SbpfInsn.consts, SbpfBeWidth.bytes]
  | store w b off src => have := src_consts_le src; simp only [SbpfInsn.consts, List.length_append, List.length_cons, List.length_nil]; omega
  | _ => simp [SbpfInsn.consts]

theorem block_consts_le (p : SbpfCfgProg) (b : SbpfBlock) : (b.consts p).length ≤ 2 + 8 * b.body.length := by
  have h1 : ∀ is : List SbpfInsn, (is.flatMap (·.consts p)).length ≤ 8 * is.length := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      have := insn_consts_le p i
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have h2 : b.term.consts.length ≤ 1 := by
    cases b.term <;> simp only [SbpfTerm.consts, List.length_nil, Nat.zero_le]
    exact src_consts_le _
  have := h1 b.body
  simp only [SbpfBlock.consts, List.length_cons, List.length_append]; omega

theorem eraseDups_length_le {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    have h1 := List.length_filter_le (fun b => !b == a) l
    have h2 := eraseDups_length_le n (l.filter fun b => !b == a) (by simp only [List.length_cons] at h; omega)
    rw [List.eraseDups_cons]
    simp only [List.length_cons]; omega

/-- Instructions of all blocks. -/
def bodies (bs : List SbpfBlock) : Nat := (bs.map (·.body.length)).sum

theorem idBound_le (p : SbpfCfgProg) : idBound p ≤ 60 + 72 * bodies p.blocks + 194 * p.blocks.length := by
  have h1 : ∀ bs : List SbpfBlock, (bs.flatMap (·.consts p)).length + (bs.map (·.idCount)).sum ≤ 72 * bodies bs + 194 * bs.length := by
    intro bs
    induction bs with
    | nil => simp [bodies]
    | cons b bs ih =>
      have := block_consts_le p b
      simp only [bodies, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons, SbpfBlock.idCount, stride] at ih ⊢
      omega
  have h2 := h1 p.blocks
  have h3 := eraseDups_length_le _ (fixedConsts p ++ p.blocks.flatMap (·.consts p)) (Nat.le_refl _)
  have h4 : (fixedConsts p).length = 28 := by simp [fixedConsts, memField]
  simp only [idBound, firstTemp, pool]
  rw [List.length_append, h4] at h3
  omega

theorem SbpfStmt.blocks_bodies : ∀ (s : SbpfStmt) (l next h n : Nat), bodies (s.blocks l next h n) = s.insns
  | .code .., _, _, _, _ => by simp [blocks, bodies, insns]
  | .seq a b, l, next, h, n => by
    have h1 := blocks_bodies a l n (b.hops h) (n + 1)
    have h2 := blocks_bodies b n next h (n + 1 + a.size)
    simp only [bodies, blocks, insns, List.map_append, List.sum_append] at h1 h2 ⊢; omega
  | .ite g a b, l, next, h, n => by
    have h1 := blocks_bodies a n (n + 2) (h + 1) (n + 3)
    have h2 := blocks_bodies b (n + 1) (n + 2) (h + 1) (n + 3 + a.size)
    simp only [bodies, blocks, insns, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_nil] at h1 h2 ⊢
    omega
  | .loop g b, l, next, h, n => by
    have h1 := blocks_bodies b (n + 1) (n + 2) ((if g.cost = 0 then max (b.hops 0) (h + 1) + 1 else 0) + 1) (n + 4)
    simp only [bodies, blocks, insns, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_nil] at h1 ⊢
    omega
  | .doWhile b g, l, next, h, n => by
    have h1 := blocks_bodies b (n + 1) (n + 2) 0 (n + 4)
    simp only [bodies, blocks, insns, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_nil] at h1 ⊢
    omega

theorem SbpfStmt.toProg_ids (s : SbpfStmt) (w : Nat) (base : BitVec 64) (ec sw : Nat) :
    idBound (s.toProg w base ec sw) ≤ 60 + 72 * s.insns + 194 * (s.size + 2) := by
  have h1 := idBound_le (s.toProg w base ec sw)
  have h2 : bodies (s.toProg w base ec sw).blocks = s.insns := by
    have := s.blocks_bodies 1 2 0 3
    simp only [bodies, toProg, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil] at this ⊢
    omega
  have h3 : (s.toProg w base ec sw).blocks.length = s.size + 2 := by
    rw [← List.length_map (f := (·.label)), toProg_labels, List.length_map, List.length_append, labels_length]; rfl
  rw [h2, h3] at h1; exact h1

/-! ## The dispatch loop with one case for each index -/

variable {p : JumpProg}

/-- Jumps carry at most six moves. -/
def ShortMoves (p : JumpProg) : Prop := ∀ (pc t : Nat) (is : List SbpfInsn), p.code[pc]? = some (.ja t is) → is.length ≤ 6

theorem chunk_one (h : ShortMoves p) (x : Nat) : (chunk p (fun _ => true) 1 x).1.length ≤ 6 := by
  unfold chunk
  split
  · simp
  · rename_i t is ht; simp only [ite_true]; exact h x t is ht
  · simp
  · simp

theorem single_small (h : ShortMoves p) (x : Nat) : (single p x).1.size ≤ 3 ∧ (single p x).1.insns ≤ 8 := by
  have hc := chunk_one h x
  unfold single
  split
  · rename_i g y n hg
    have hpre : g.pre.length ≤ 6 := by
      unfold guardAt at hg
      simp only at hg
      split at hg
      · split at hg
        · cases hg; exact hc
        · cases hg
      · cases hg
    simp only [SbpfStmt.size, SbpfStmt.insns, setPc, List.length_cons, List.length_nil]; omega
  · simp only [SbpfStmt.size, SbpfStmt.insns, setPc, List.length_cons, List.length_nil]; omega

theorem tree_small : ∀ (f : Nat) (xs : List (Nat × SbpfStmt)), (∀ x ∈ xs, x.2.size ≤ 3 ∧ x.2.insns ≤ 8) →
    (tree f xs).size ≤ 6 * xs.length ∧ (xs ≠ [] → (tree f xs).size + 3 ≤ 6 * xs.length) ∧ (tree f xs).insns ≤ 8 * xs.length
  | f, [], _ => by cases f <;> simp [tree, SbpfStmt.size, SbpfStmt.insns]
  | f, [x], h => by
    have := h x (by simp)
    cases f <;> simp only [tree, List.length_cons, List.length_nil] <;> exact ⟨by omega, fun _ => by omega, by omega⟩
  | 0, x :: y :: zs, _ => by
    simp only [tree, SbpfStmt.size, SbpfStmt.insns, List.length_cons, List.length_nil]
    exact ⟨by omega, fun _ => by omega, by omega⟩
  | f + 1, x :: y :: zs, h => by
    generalize hxs : x :: y :: zs = xs at *
    have hl : 2 ≤ xs.length := by rw [← hxs]; simp
    have h1 := tree_small f (xs.take (xs.length / 2)) fun x hx => h x (List.mem_of_mem_take hx)
    have h2 := tree_small f (xs.drop (xs.length / 2)) fun x hx => h x (List.mem_of_mem_drop hx)
    have n1 : xs.take (xs.length / 2) ≠ [] := by
      intro e; have := congrArg List.length e; simp only [List.length_take, List.length_nil] at this; omega
    have n2 : xs.drop (xs.length / 2) ≠ [] := by
      intro e; have := congrArg List.length e; simp only [List.length_drop, List.length_nil] at this; omega
    have h3 := h1.2.1 n1
    have h4 := h2.2.1 n2
    have h5 := h1.2.2
    have h6 := h2.2.2
    simp only [List.length_take, List.length_drop] at h3 h4 h5 h6
    have e : tree (f + 1) xs = .ite { cond := .jlt, dst := scratch, src := .imm (.ofNat 32 (((xs.drop (xs.length / 2)).head?.map (·.1)).getD 0)), cost := 0 }
        (tree f (xs.take (xs.length / 2))) (tree f (xs.drop (xs.length / 2))) := by rw [← hxs]; rfl
    rw [e]
    simp only [SbpfStmt.size, SbpfStmt.insns, List.length_nil]
    exact ⟨by omega, fun _ => by omega, by omega⟩

theorem allCases_small (h : ShortMoves p) : Small p.code.size (dispatchCases p (allCases p)) := by
  have h1 := tree_small (allCases p).length ((allCases p).map fun c => (c.1, c.2.1)) (by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hc
    exact single_small h y)
  have hl : (allCases p).length = p.code.size := by simp [allCases]
  simp only [List.length_map, hl] at h1
  simp only [Small, dispatchCases, dispatch, SbpfStmt.size, SbpfStmt.insns, setPc, List.length_cons, List.length_nil, List.length_map, hl]
  omega

theorem structurize_small (h : ShortMoves p) : Small p.code.size (structurize p) := by
  unfold structurize
  simp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.2
    · exact allCases_small h

/-- **The number of ids is linear in the length of the program.** -/
theorem structurizeSbpf_ids (h : ShortMoves p) : idBound (structurizeSbpf p) ≤ 1740 * p.code.size + 2000 := by
  have h1 := structurize_small h
  have h2 := (structurize p).toProg_ids p.memWords p.memBase 0 p.spillWords
  simp only [Small] at h1
  exact Nat.le_trans h2 (by omega)

/-- **A program of moderate size can be compiled.** -/
theorem runnable_of_bounds (hu : ∀ i ∈ p.code.toList, i.user = true) (h : ShortMoves p) (hn : p.code.size ≤ 2 ^ 20)
    (hm : p.memWords + p.spillWords ≤ 2 ^ 26) :
    idBound (structurizeSbpf p) ≤ 2 ^ 32 ∧ (structurizeSbpf p).fields * 32 < 2 ^ 32 ∧ (structurizeSbpf p).Runnable := by
  have h1 := structurizeSbpf_ids h
  have h2 : (structurizeSbpf p).fields * 32 < 2 ^ 32 := by
    show (memField + (p.memWords + p.spillWords)) * 32 < 2 ^ 32
    simp only [memField]; omega
  have h3 : idBound (structurizeSbpf p) ≤ 2 ^ 32 := by omega
  exact ⟨h3, h2, structurizeSbpf_runnable hu (by omega) h3 h2⟩

#leanspv_verify_axioms structurizeSbpf_ids
#leanspv_verify_axioms runnable_of_bounds

end LeanSpv.Sbpf
