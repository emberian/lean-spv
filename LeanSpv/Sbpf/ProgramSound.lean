import LeanSpv.Sbpf.InsnSound
import LeanSpv.Sbpf.ControlSound
import LeanSpv.Cfg.Shape

/-!
# One lane runs its program (`LeanSpv.Sbpf.ProgramSound`)

`lane_finishes`: the compiled program, run by one lane on its own, returns, and its record then holds
the final state of `eval`. A running lane is followed block by block for as long as `runFrom` runs;
a stopped one along the edges `DrainTable.drain` chooses, whose distances to an exit decrease.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Cfg (Block Fn Term)
open LeanSpv.Simt

/-! ## Shape -/

theorem lowerBlocks_shape (x : Ctx) : ∀ (bs : List SbpfBlock) (n : Nat),
    Cfg.BlocksSameShape
      (bs.map fun b => ({ label := b.label, merge := b.merge, body := b.body, term := b.term.shape } :
        Block SbpfInsn)) (lowerBlocks x n bs)
  | [], _ => .nil
  | b :: bs, n => by
    refine .cons ⟨rfl, rfl, rfl, ?_⟩ (lowerBlocks_shape x bs _)
    cases h : b.term <;> simp [lowerBlock, h, SbpfTerm.shape, SbpfTerm.lower, Term.SameShape]

theorem compile_shape (p : SbpfCfgProg) : p.cfg.SameShape (compileSbpfWave32 p) :=
  lowerBlocks_shape (ctx p) p.blocks (firstTemp p)

/-! ## Finding blocks -/

theorem lowerBlocks_find (x : Ctx) (l : Id) : ∀ (bs : List SbpfBlock) (n : Nat) (b : SbpfBlock),
    bs.find? (·.label == l) = some b → ∃ m, n ≤ m ∧ m + b.idCount ≤ n + (bs.map (·.idCount)).sum ∧
      (lowerBlocks x n bs).find? (·.label == l) = some (lowerBlock x m b)
  | [], _, _, h => by simp at h
  | b' :: bs, n, b, h => by
    have hl : (lowerBlock x n b').label = b'.label := rfl
    simp only [lowerBlocks, List.find?_cons, hl, List.map_cons, List.sum_cons] at h ⊢
    split at h
    · cases h
      exact ⟨n, Nat.le_refl _, by omega, rfl⟩
    · obtain ⟨m, h1, h2, h3⟩ := lowerBlocks_find x l bs (n + b'.idCount) b h
      exact ⟨m, by omega, by omega, h3⟩

theorem compile_block {p : SbpfCfgProg} {l : Id} {b : SbpfBlock} (h : p.block? l = some b) :
    ∃ m, firstTemp p ≤ m ∧ m + b.idCount ≤ idBound p ∧
      (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) m b) :=
  lowerBlocks_find (ctx p) l p.blocks (firstTemp p) b h

theorem compile_entry (p : SbpfCfgProg) : (compileSbpfWave32 p).entry = p.entry := by
  unfold Fn.entry compileSbpfWave32 SbpfCfgProg.entry
  cases p.blocks <;> rfl

section Site
variable {prog : Prog} {l : Id} {B : Block Instr} (h : prog.block? l = some B)
include h

theorem site_label : siteAt prog l 0 = some (.label B) := by simp [siteAt, h]

theorem site_instr {j : Nat} {i : Instr} (hj : B.body[j]? = some i) :
    siteAt prog l (1 + j) = some (.instr B i) := by
  rw [Nat.add_comm]; simp [siteAt, h, hj]

theorem site_term : siteAt prog l (B.body.length + 1) = some (.term B) := by simp [siteAt, h]

end Site

/-! ## What a well-formed program guarantees -/

/-- Targets exist and are not the entry block. -/
theorem wf_target {p : SbpfCfgProg} (hw : p.WellFormed) {b : SbpfBlock} (hb : b ∈ p.blocks) {l : Id}
    (hl : l ∈ b.term.shape.succs) : (∃ b', p.block? l = some b') ∧ l ≠ p.entry := by
  obtain ⟨hwf, d, -, hall, -⟩ := Cfg.checkStructuredCfg_sound _ hw.structured
  have hlab : p.cfg.labels = p.blocks.map (·.label) := by simp [SbpfCfgProg.cfg, Fn.labels]
  have hmem : b.label ∈ p.cfg.labels := by rw [hlab]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hblock : p.cfg.block? b.label = some
      { label := b.label, merge := b.merge, body := b.body, term := b.term.shape } := by
    have hn := hwf.nodup
    rw [hlab] at hn
    unfold Fn.block? SbpfCfgProg.cfg
    generalize p.blocks = bs at hb hn
    induction bs with
    | nil => cases hb
    | cons c cs ih =>
      simp only [List.map_cons, List.nodup_cons, List.find?_cons] at hn ⊢
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · have : (c.label == b.label) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro e; exact hn.1 (e ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
        rw [this]; exact ih hb hn.2
  have hsucc : l ∈ p.cfg.succs b.label := by rw [Fn.succs, hblock]; exact hl
  constructor
  · have := hwf.targets _ hmem l (by simp [Fn.structSucc, hsucc])
    rw [hlab] at this
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp this
    cases hf : p.block? b'.label with
    | some c => exact ⟨c, rfl⟩
    | none =>
      have := List.find?_eq_none.mp hf b' hb'
      simp at this
  · intro he
    have hen : p.cfg.entry = p.entry := by
      unfold Fn.entry SbpfCfgProg.cfg SbpfCfgProg.entry; cases p.blocks <;> rfl
    have := hall.entryNotTargeted _ hmem
    rw [hen, ← he] at this
    simp [Cfg.Rules.isEdge, hsucc] at this

theorem next_mem {s : SbpfState} {t : SbpfTerm} {l : Id} (h : t.next s = some l) : l ∈ t.shape.succs := by
  cases t <;> simp only [SbpfTerm.next, reduceCtorEq, Option.some.injEq] at h
  · subst h; simp [SbpfTerm.shape, Term.succs]
  · subst h; split <;> simp [SbpfTerm.shape, Term.succs]

theorem drain_mem {d : DrainTable} {t : SbpfTerm} {l : Id} (h : d.drain t = some l) : l ∈ t.shape.succs := by
  cases t <;> simp only [DrainTable.drain, reduceCtorEq, Option.some.injEq] at h
  · subst h; simp [SbpfTerm.shape, Term.succs]
  · subst h; split <;> simp [SbpfTerm.shape, Term.succs]

theorem block_mem {p : SbpfCfgProg} {l : Id} {b : SbpfBlock} (h : p.block? l = some b) :
    b ∈ p.blocks ∧ b.label = l :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem block_consts {p : SbpfCfgProg} {b : SbpfBlock} (hb : b ∈ p.blocks) :
    ∀ c ∈ b.consts p, c ∈ (ctx p).pool := fun c hc =>
  List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, hc⟩))

/-! ## One block -/

section
variable {p : SbpfCfgProg} {g u : Nat}

/-- Where the lane goes from a block: a running lane follows the program, a stopped one drains. -/
def follow (p : SbpfCfgProg) (s : SbpfState) (t : SbpfTerm) : Option Id :=
  if s.status = 0 then t.next s else (drainTable p).drain t

/-- What holds before the terminator, whose code is numbered from `n`. -/
def AtTerm (p : SbpfCfgProg) (g u n : Nat) (t : SbpfTerm) (s : SbpfState) (σ : LC) : Prop :=
  match t with
  | .exit => Record p g u s σ.cells
  | .jmp _ => Base (ctx p) g u s σ
  | .br c d src l m => Base (ctx p) g u s σ ∧ σ.getS (tid n 11) = some (.bool
      (if s.status = 0 then evalCond c (s.regs d) (src.val s) else (drainTable p).first l m))

theorem main_sound (hw : p.WellFormed) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {b : SbpfBlock} (hb : b ∈ p.blocks) {n : Nat} (h1 : firstTemp p ≤ n) (h2 : n + b.idCount ≤ idBound p)
    {s : SbpfState} {σ : LC} (h : Base (ctx p) g u s σ) :
    wp (owns p g u) (mainCode (ctx p) n b)
      (AtTerm p g u (n + stride * (b.body.length + 2)) b.term (runBody p b s)) σ := by
  have hc := consts_ctx p
  have hid := hw.ids
  have hm := block_consts hb
  have h1' : 32 + (ctx p).pool.length ≤ n := h1
  simp only [SbpfBlock.idCount, stride] at h2 ⊢
  have hf1 : Fresh (ctx p) (n + stride) := ⟨by omega, by simp only [stride]; omega⟩
  have hcost : b.cost < 2 ^ 64 := by simp only [SbpfBlock.cost]; omega
  rw [mainCode, List.append_assoc, wp_append]
  refine wp_mono (fun σ₁ r1 => ?_) (charge_sound (q := owns p g u) hc hf1 h (c := b.cost) hcost
    (hm _ (by simp [SbpfBlock.consts, SbpfBlock.costConst])))
  rw [wp_append]
  have r1' : Rel (ctx p) g u (n + 2 * stride) (tid (n + stride) 4) (charge b.cost s) σ₁ := by
    have : n + stride + stride = n + 2 * stride := by omega
    exact this ▸ r1
  refine wp_mono (fun σ₂ r2 => ?_) (body_sound hc hu hg b.body (by simp only [stride]; omega)
    (by simp only [stride]; omega) r1' fun i hi c hci => hm c (by
      simp only [SbpfBlock.consts, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact .inr (.inl ⟨i, hi, hci⟩)))
  have hs : b.body.foldl (stepInsn p) (charge b.cost s) = runBody p b s := rfl
  have hn : n + 2 * stride + stride * b.body.length = n + 64 * (b.body.length + 2) := by
    simp only [stride]; omega
  rw [hn] at r2
  change Rel _ _ _ _ _ (b.body.foldl (stepInsn p) (charge b.cost s)) _ at r2
  rw [hs] at r2
  have hf2 : Fresh (ctx p) (n + 64 * (b.body.length + 2)) := ⟨by omega, by simp only [stride]; omega⟩
  cases ht : b.term with
  | exit =>
    refine wp_mono (fun σ₃ ⟨b3, r3⟩ => ?_) (copyOut_sound hc hf2 hu hg r2.toBase 13 (Nat.le_refl _))
    intro k hk
    by_cases h13 : k < 13
    · exact r3 k h13
    · exact b3.mem k (by omega) hk
  | jmp t => exact r2.toBase
  | br c d src t f =>
    refine br_sound (q := owns p g u) hc hf2 r2 fun k hk => hm k ?_
    simp only [SbpfBlock.consts, List.mem_cons, List.mem_append, ht, SbpfTerm.consts]
    exact .inr (.inr hk)

/-- From the start of a block's main code, the lane finishes if it does from wherever it goes. -/
theorem block_finishes (hw : p.WellFormed) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {l : Id} {b : SbpfBlock} (hl : p.block? l = some b) {n : Nat} (h1 : firstTemp p ≤ n)
    (h2 : n + b.idCount ≤ idBound p) (hB : (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) n b))
    {pre : List Instr} (hpre : (lowerBlock (ctx p) n b).body = pre ++ mainCode (ctx p) n b)
    {s : SbpfState} {σ : LC} (h : Base (ctx p) g u s σ) {d : Dyn} (hd : d.label = l) {prev : Id}
    {stack : List Frame} {po : Nat} {R : SbpfState}
    (hexit : follow p (runBody p b s) b.term = none → R = runBody p b s)
    (hnext : ∀ l', follow p (runBody p b s) b.term = some l' → ∀ σ' d' prev' stack' po',
      Base (ctx p) g u (runBody p b s) σ' → d'.label = l' →
      Finishes (owns p g u) (compileSbpfWave32 p) (σ'.th d' 0 prev' stack' po') σ'.cells
        (Record p g u R)) :
    Finishes (owns p g u) (compileSbpfWave32 p) (σ.th d (1 + pre.length) prev stack po) σ.cells
      (Record p g u R) := by
  subst hd
  have hb := (block_mem hl).1
  obtain ⟨σ₁, hr, hpost⟩ := wp_iff.mp (main_sound hw hu hg hb h1 h2 h)
  obtain ⟨k, po₁, hruns⟩ := runL_sound (prog := compileSbpfWave32 p) (b := lowerBlock (ctx p) n b)
    (d := d) (prev := prev) (stack := stack) (mainCode (ctx p) n b) (1 + pre.length) po
    (fun j i hj => by
      rw [Nat.add_assoc]
      refine site_instr hB ?_
      rw [hpre, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj) hr
  refine .of_runs hruns ?_
  have hsite : siteAt (compileSbpfWave32 p) d.label (1 + pre.length + (mainCode (ctx p) n b).length) =
      some (.term (lowerBlock (ctx p) n b)) := by
    rw [← site_term hB, hpre, List.length_append]; congr 1; omega
  have hterm : (lowerBlock (ctx p) n b).term = b.term.lower (n + stride * (b.body.length + 2)) := rfl
  -- a branch to `l'`
  have go : ∀ l', follow p (runBody p b s) b.term = some l' → Base (ctx p) g u (runBody p b s) σ₁ →
      execTerm (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁)
        (lowerBlock (ctx p) n b) = .ok ((σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev
          stack po₁).goto (lowerBlock (ctx p) n b) l') →
      Finishes (owns p g u) (compileSbpfWave32 p)
        (σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁) σ₁.cells
        (Record p g u R) := by
    intro l' hf hbase he
    obtain ⟨d', stack', hd', hgo⟩ := goto_th σ₁ d (1 + pre.length + (mainCode (ctx p) n b).length) prev
      stack po₁ (lowerBlock (ctx p) n b) l'
    rw [hgo] at he
    exact .of_runs (.head rfl (step_term hsite he) (.refl _ _)) (hnext l' hf σ₁ d' _ stack' po₁ hbase hd')
  cases ht : b.term with
  | exit =>
    rw [ht] at hpost hexit
    have hR : R = runBody p b s := hexit (by unfold follow; split <;> rfl)
    refine ⟨1, { σ₁.th d (1 + pre.length + (mainCode (ctx p) n b).length) prev stack po₁ with
      running := false }, σ₁.cells, .head rfl (step_term hsite ?_) (.refl _ _), rfl, hR ▸ hpost⟩
    simp only [execTerm, hterm, ht, SbpfTerm.lower, Thread.leave, LC.th]
  | jmp t =>
    rw [ht] at hpost
    refine go t (by rw [ht]; unfold follow; split <;> rfl) hpost ?_
    simp only [execTerm, hterm, ht, SbpfTerm.lower]
  | br c a src t f =>
    rw [ht] at hpost
    refine go (if (if (runBody p b s).status = 0 then
        evalCond c ((runBody p b s).regs a) (src.val (runBody p b s)) else (drainTable p).first t f) = true
      then t else f) ?_ hpost.1 ?_
    · rw [ht]; unfold follow; split <;> rfl
    · simp only [execTerm, hterm, ht, SbpfTerm.lower, LC.getScalar_th hpost.2, Res.ok_bind, Scalar.asBool]

/-- A block other than the entry starts with its main code. -/
theorem enter_block (hw : p.WellFormed) {l : Id} {b : SbpfBlock} (hl : p.block? l = some b)
    (hne : l ≠ p.entry) {P : Cells → Prop} {σ : LC} {d : Dyn} (hd : d.label = l) {prev : Id}
    {stack : List Frame} {po : Nat}
    (h : ∀ n, firstTemp p ≤ n → n + b.idCount ≤ idBound p →
      (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) n b) →
      (lowerBlock (ctx p) n b).body = [] ++ mainCode (ctx p) n b →
      Finishes (owns p g u) (compileSbpfWave32 p) (σ.th d (1 + ([] : List Instr).length) prev stack po)
        σ.cells P) :
    Finishes (owns p g u) (compileSbpfWave32 p) (σ.th d 0 prev stack po) σ.cells P := by
  subst hd
  obtain ⟨n, h1, h2, hB⟩ := compile_block hl
  have he : b.label ≠ (ctx p).prog.entry := by rw [(block_mem hl).2]; exact hne
  refine .of_runs (.head rfl (step_label (site_label hB) rfl) (.refl _ _)) (h n h1 h2 hB ?_)
  simp only [lowerBlock, he, ite_false]

/-- A stopped lane finishes, and nothing changes. -/
theorem stopped_finishes (hw : p.WellFormed) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {s : SbpfState} (hs : s.status ≠ 0) (r : Nat) : ∀ {l : Id} {b : SbpfBlock},
    (drainTable p).dist l = r → p.block? l = some b → l ≠ p.entry → ∀ {σ : LC} {d : Dyn} {prev : Id}
      {stack : List Frame} {po : Nat}, Base (ctx p) g u s σ → d.label = l →
      Finishes (owns p g u) (compileSbpfWave32 p) (σ.th d 0 prev stack po) σ.cells (Record p g u s) := by
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro l b hr hl hne σ d prev stack po h hd
    have e : runBody p b s = s := runBody_stopped hs
    refine enter_block hw hl hne hd fun n h1 h2 hB hpre => ?_
    refine block_finishes hw hu hg hl h1 h2 hB hpre h hd (fun _ => e.symm) fun l' hf σ' d' _ _ _ h' hd' => ?_
    rw [e] at hf h'
    simp only [follow, hs, ite_false] at hf
    have hbm := block_mem hl
    obtain ⟨⟨b', hb'⟩, hne'⟩ := wf_target hw hbm.1 (drain_mem hf)
    have hlt := hw.exits b hbm.1 l' hf
    rw [hbm.2, hr] at hlt
    exact ih _ hlt rfl hb' hne' h' hd'

/-- From the main code of any block, the lane finishes in the state `runFrom` computes. -/
theorem running_finishes (hw : p.WellFormed) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32) :
    ∀ (fuel : Nat) {l : Id} {b : SbpfBlock} {s : SbpfState} {n : Nat} {pre : List Instr},
      s.cu.toNat < fuel → p.block? l = some b → firstTemp p ≤ n → n + b.idCount ≤ idBound p →
      (compileSbpfWave32 p).block? l = some (lowerBlock (ctx p) n b) →
      (lowerBlock (ctx p) n b).body = pre ++ mainCode (ctx p) n b →
      ∀ (σ : LC) (d : Dyn) (prev : Id) (stack : List Frame) (po : Nat), Base (ctx p) g u s σ →
      d.label = l → Finishes (owns p g u) (compileSbpfWave32 p) (σ.th d (1 + pre.length) prev stack po)
        σ.cells (Record p g u (runFrom p fuel l s))
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _ => by omega
  | fuel + 1, l, b, s, n, pre, hfuel, hl, h1, h2, hB, hpre => by
    intro σ d prev stack po h hd
    have hbm := block_mem hl
    have er : runFrom p (fuel + 1) l s = if (runBody p b s).status ≠ 0 then runBody p b s
        else match b.term.next (runBody p b s) with
          | none => runBody p b s
          | some l' => runFrom p fuel l' (runBody p b s) := by simp only [runFrom, hl]; rfl
    by_cases hs : (runBody p b s).status = 0
    · have hlt := runBody_cu_lt hs
      have : 0 < b.cost := Nat.succ_pos _
      refine block_finishes hw hu hg hl h1 h2 hB hpre h hd (fun hf => ?_)
        fun l' hf σ' d' prev' stack' po' h' hd' => ?_
      · simp only [follow, hs, ite_true] at hf
        rw [er]; simp [hs, hf]
      · simp only [follow, hs, ite_true] at hf
        obtain ⟨⟨b', hb'⟩, hne'⟩ := wf_target hw hbm.1 (next_mem hf)
        have er' : runFrom p (fuel + 1) l s = runFrom p fuel l' (runBody p b s) := by
          rw [er]; simp [hs, hf]
        rw [er']
        exact enter_block hw hb' hne' hd' fun n' h1' h2' hB' hpre' =>
          running_finishes hw hu hg fuel (by omega) hb' h1' h2' hB' hpre' _ _ _ _ _ h' hd'
    · have er' : runFrom p (fuel + 1) l s = runBody p b s := by
        rw [er]; simp only [hs, ne_eq, not_false_eq_true, ite_true]
      rw [er']
      refine block_finishes hw hu hg hl h1 h2 hB hpre h hd (fun _ => rfl)
        fun l' hf σ' d' prev' stack' po' h' hd' => ?_
      simp only [follow, hs, ite_false] at hf
      obtain ⟨⟨b', hb'⟩, hne'⟩ := wf_target hw hbm.1 (drain_mem hf)
      exact stopped_finishes hw hu hg hs _ rfl hb' hne' h' hd'

/-- Built-ins of lane `u` in workgroup `g`. -/
def builtins (g u : Nat) : Builtin → BitVec 32
  | .localInvocationIndex => BitVec.ofNat 32 u
  | .globalInvocationIdX => BitVec.ofNat 32 (g * 32 + u)
  | .workgroupIdX => BitVec.ofNat 32 g
  | .subgroupInvocationId => BitVec.ofNat 32 u
  | .subgroupSize => 32

/-- The initial register file binds every name to what it stands for. -/
theorem starting (hp : 32 + (pool p).length ≤ 2 ^ 32) {s : SbpfState} {c : Cells} (hc : Record p g u s c) :
    Starting (ctx p) g u s ⟨(sbpfInterface p).regs (builtins g u), [], c⟩ := by
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, rfl, hc⟩
  have hk : k ∈ pool p := hk
  have hlt := List.idxOf_lt_length_of_mem hk
  have key : ∀ (l : List Scalar) (j : Nat), k ∈ l → 32 + j + l.length ≤ 2 ^ 32 →
      ((l.mapIdx fun i c => ((UInt32.ofNat (32 + (i + j)) : Id), Preload.const c)).map
        fun (id, q) => (id, q.value (builtins g u))).lookup (UInt32.ofNat (32 + (l.idxOf k + j))) =
          some (.scalar k) := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro j hm hb
      simp only [List.length_cons] at hb
      rw [List.mapIdx_cons, List.map_cons, List.lookup_cons]
      by_cases ha : a = k
      · subst ha; simp [Preload.value]
      · have hm' : k ∈ l := by
          rcases List.mem_cons.mp hm with h | h
          · exact absurd h.symm ha
          · exact h
        have hi : (a :: l).idxOf k = l.idxOf k + 1 := by
          rw [List.idxOf_cons]; simp [ha]
        have hl := List.idxOf_lt_length_of_mem hm'
        have hne : (UInt32.ofNat (32 + ((a :: l).idxOf k + j)) == UInt32.ofNat (32 + (0 + j))) = false := by
          rw [beq_eq_false_iff_ne, ne_eq, ofNat_inj (by omega) (by omega)]; omega
        rw [hne]
        have := ih (j + 1) hm' (by omega)
        rw [hi, show l.idxOf k + 1 + j = l.idxOf k + (j + 1) by omega]
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this
  have h0 := key (pool p) 0 hk (by omega)
  have kn : (ctx p).k k = UInt32.ofNat (32 + ((pool p).idxOf k + 0)) := rfl
  have hnat : ((ctx p).k k).toNat = 32 + (pool p).idxOf k := by
    rw [Ctx.k, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 32) hp)]
    rfl
  have ne : ∀ r : Id, r.toNat < 32 → ((ctx p).k k == r) = false := by
    intro r hr; rw [beq_eq_false_iff_ne]; intro e; rw [e] at hnat; omega
  unfold LC.getS
  simp only [Interface.regs, sbpfInterface, List.map_cons, List.cons_append,
    List.nil_append, List.lookup_cons, ne idSsbo (by decide), ne idLocal (by decide), ne idGroup (by decide)]
  rw [kn]
  simp only [Nat.add_zero] at h0 ⊢
  rw [h0]

/-- One lane, from the start of the program. -/
theorem lane_finishes (hw : p.WellFormed) (hu : u < 32) (hg : (g + 1) * p.fields * 32 ≤ 2 ^ 32)
    {s : SbpfInit} {c : Cells} (hc : Record p g u s c) :
    Finishes (owns p g u) (compileSbpfWave32 p)
      { dyn := .entry (compileSbpfWave32 p).entry, regs := (sbpfInterface p).regs (builtins g u) } c
      (Record p g u (eval p s)) := by
  have hid := hw.ids
  have hne : p.blocks ≠ [] := by
    obtain ⟨hwf, -⟩ := Cfg.checkStructuredCfg_sound _ hw.structured
    intro h; exact hwf.nonempty (by simp [SbpfCfgProg.cfg, h])
  obtain ⟨b, hb⟩ : ∃ b, p.block? p.entry = some b := by
    unfold SbpfCfgProg.block? SbpfCfgProg.entry
    cases h : p.blocks with
    | nil => exact absurd h hne
    | cons b bs => exact ⟨b, by simp⟩
  obtain ⟨n, h1, h2, hB⟩ := compile_block hb
  have hn : n + 64 ≤ idBound p := by
    simp only [SbpfBlock.idCount, stride] at h2; omega
  have hp : 32 + (pool p).length ≤ 2 ^ 32 := by simp only [firstTemp] at h1; omega
  have hf : Fresh (ctx p) n := ⟨h1, by simp only [stride]; omega⟩
  obtain ⟨σ₁, hr, hbase⟩ := wp_iff.mp (prologue_sound (consts_ctx p) hf hu hg (starting hp hc))
  have hbody : (lowerBlock (ctx p) n b).body = prologue (ctx p) n ++ mainCode (ctx p) n b := by
    have : b.label = (ctx p).prog.entry := (block_mem hb).2
    simp only [lowerBlock, this, ite_true]
  let d : Dyn := .entry p.entry
  have hd : d.label = p.entry := rfl
  obtain ⟨k, po₁, hruns⟩ := runL_sound (prog := compileSbpfWave32 p) (b := lowerBlock (ctx p) n b)
    (d := d) (prev := 0) (stack := []) (prologue (ctx p) n) 1 0
    (fun j i hj => by
      refine site_instr hB ?_
      rw [hbody, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj) hr
  rw [compile_entry]
  refine .of_runs (.head rfl (step_label (prev := 0) (stack := []) (po := 0) (d := d)
    (σ := ⟨(sbpfInterface p).regs (builtins g u), [], c⟩) (site_label hB) rfl) (.refl _ _)) ?_
  refine .of_runs hruns ?_
  exact running_finishes hw hu hg _ (Nat.lt_succ_self _) hb h1 h2 hB hbody _ _ _ _ _ hbase hd

end

#leanspv_verify_axioms lane_finishes

end LeanSpv.Sbpf
