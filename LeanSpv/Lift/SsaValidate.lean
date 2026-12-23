import LeanSpv.Lift.Decorations
import LeanSpv.Cfg.OfModule

/-!
# SSA dominance, typing and structured control flow (`LeanSpv.Lift.SsaValidate`)

What `LeanSpv.Binary.validate` leaves open. `checkSsaAndCfg` accepts a module when

* every id in the global section is defined before it is used;
* every function body satisfies `Cfg.checkStructuredCfgFast`;
* in a reachable block, every operand is a module-level id, a parameter, a result of an earlier
  instruction of the block, or a result of a block that strictly dominates it;
* every `OpPhi` operand is available at the end of its parent block.

Dominance here is along branch edges (`Dominates`), as §2.16 has it. The structural dominance of
`Cfg.Dominance` also follows merge edges and is the smaller relation: a value defined in the body of a
loop may be used after the loop, though the edge from the header to the merge block bypasses the body.
`checkSsaAndCfg_sound` states the rules with path-defined relations.
`checkTypes` is the type discipline of the integer compute subset, one rule per instruction.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Core.Bits LeanSpv.Grammar LeanSpv.Binary LeanSpv.Cfg

inductive SsaError where
  | globalOrder (op : Opcode) (id : Id)
  | cfg (function : Id) (rules : List String)
  | notDominated (function block : Id) (op : Opcode) (id : Id)
  | phiValue (function block parent id : Id)
  deriving DecidableEq, Repr, Inhabited

instance : ToString SsaError where
  toString
    | .globalOrder o i => s!"{o} uses id {i} before its definition"
    | .cfg f rs => s!"function {f} is not structured: {", ".intercalate rs}"
    | .notDominated f b o i => s!"function {f}, block {b}: {o} uses id {i}, whose definition does not dominate it"
    | .phiValue f b p i => s!"function {f}, block {b}: OpPhi takes id {i} from block {p}, where it is not available"

/-! ## Dominance along branches -/

variable {ι : Type}

/-- Some path of branches leads from the entry block to `b`. -/
def Reachable (g : Fn ι) (b : Id) : Prop := PathIn g.succs anyNode g.entry b

/-- `b` is reachable, and every path of branches from the entry block to `b` includes `a`. -/
def Dominates (g : Fn ι) (a b : Id) : Prop :=
  Reachable g b ∧ ¬ PathIn g.succs (except a) g.entry b

/-- Structural dominance implies dominance, for reachable blocks. -/
theorem Dominates.of_sdom {g : Fn ι} {a b : Id} (h : SDom g a b) (hr : Reachable g b) :
    Dominates g a b := by
  have mono : ∀ c, PathIn g.succs (except a) g.entry c → PathIn g.structSucc (except a) g.entry c := by
    intro c hp
    induction hp with
    | refl ho => exact .refl ho
    | tail _ hn ho ih => exact .tail ih (by simp [Fn.structSucc, hn]) ho
  exact ⟨hr, fun hp => h.2.2 (mono b hp)⟩

/-- For each block the set of the blocks that dominate it, by number, and `n` if it is unreachable. -/
structure DomTable where
  n   : Nat
  pos : Id → Nat
  dom : Trie Nat

namespace DomTable

def reachable (t : DomTable) (b : Id) : Bool := Nat.blt (t.pos b) t.n && !(at0 t.dom (t.pos b)).testBit t.n
def dominates (t : DomTable) (a b : Id) : Bool := t.reachable b && Nat.blt (t.pos a) t.n && (at0 t.dom (t.pos b)).testBit (t.pos a)

/-- The table has the meaning its fields are given. -/
structure Correct (g : Fn ι) (t : DomTable) : Prop where
  reachable : ∀ b, t.reachable b = true ↔ Reachable g b
  dominates : ∀ a b, t.dominates a b = true → Dominates g a b

/-- A block is dominated by itself and by what dominates all its predecessors. -/
def eqns (w entry : Nat) (nodes : List Node) (preds : Trie Nat) : List Eqn :=
  nodes.map fun x => { key := x.pos, nbrs := elems (at0 preds x.pos), keep := if x.pos = entry then bit x.pos else below w, hold := bit x.pos }

def make (g : Fn ι) : DomTable :=
  let p := posOf g (positions g)
  let n := g.blocks.length
  let nodes := g.blocks.map (mkNode p)
  ⟨n, p, Solve.solve n (n + 1) (eqns (n + 1) (p g.entry) nodes (Facts.inverse nodes (·.succ)))⟩

theorem make_correct {g : Fn ι} (h : WellFormed g) : (make g).Correct g := by
  have H := numbered_of ⟨h.nonempty, h.nodup, h.targets⟩
  have honto := fun x => (posOf_spec g x).2
  let p := posOf g (positions g)
  let es := eqns (g.blocks.length + 1) (p g.entry) (g.labels.map (nodeOf g p)) (factsOf g p).preds
  have hdom : (make g).dom = Solve.solve g.blocks.length (g.blocks.length + 1) es := by simp only [make, nodes_eq h.nodup]; rfl
  have hsucc : ∀ a ∈ g.labels, ∀ b ∈ g.succs a, b ∈ g.labels := fun a ha b hb => H.succ_mem ha hb
  have hkeys : ∀ e ∈ es, ∃ x ∈ g.labels, e = ⟨p x, elems (at0 (factsOf g p).preds (p x)),
      if p x = p g.entry then bit (p x) else below (g.blocks.length + 1), bit (p x)⟩ := by
    intro e he
    simp only [es, eqns, List.map_map, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact ⟨x, hx, rfl⟩
  have hmem : ∀ x ∈ g.labels, ∃ e ∈ es, e.key = p x := by
    intro x hx
    simp only [es, eqns, List.map_map]
    exact ⟨_, List.mem_map_of_mem hx, rfl⟩
  -- `i` is in the set of `b` when no path that avoids the block `i` leads to `b`
  have key : ∀ i < g.blocks.length + 1, ∀ ok : Id → Bool, (∀ x ∈ g.labels, ok x = !decide (p x = i)) → ∀ b ∈ g.labels,
      (at0 (make g).dom (p b)).testBit i = true ↔ ¬ PathIn g.succs ok g.entry b := by
    intro i hi ok hok b hb
    obtain ⟨e, he, hk⟩ := hmem b hb
    have hs := Solve.solve_spec (n := g.blocks.length) (w := g.blocks.length + 1) (fun e he => by
        obtain ⟨x, hx, rfl⟩ := hkeys e he; exact H.lt x hx) (fun e he y hy => by
        obtain ⟨x, hx, rfl⟩ := hkeys e he
        obtain ⟨z, hz, rfl, -⟩ := (H.preds_rep hx y).mp (mem_elems.mp hy)
        exact hmem z hz) he hi
    rw [hk] at hs
    rw [hdom]
    refine hs.trans (not_congr (leaves_forward (L := (· ∈ g.labels)) H.inj hsucc H.entry_mem (fun e he => ?_) (fun x hx ho => ?_) hb))
    · obtain ⟨x, hx, rfl⟩ := hkeys e he
      refine ⟨x, hx, rfl, fun h => ?_, fun h => ?_, fun y hy => ?_⟩
      · dsimp only at h
        split at h
        · rename_i hx'; exact ⟨H.inj _ _ hx H.entry_mem hx', by rw [hok x hx, ← testBit_bit, h]; rfl⟩
        · rw [testBit_below, decide_eq_false_iff_not] at h; exact absurd hi h
      · dsimp only at h
        rw [hok x hx, ← testBit_bit, h]; rfl
      · obtain ⟨z, hz, rfl, h⟩ := (H.preds_rep hx y).mp (mem_elems.mp hy)
        exact ⟨z, hz, rfl, h⟩
    · obtain ⟨e, he, hk⟩ := hmem x hx
      obtain ⟨y, hy, rfl⟩ := hkeys e he
      obtain rfl := H.inj y x hy hx hk
      rw [hok y hx, Bool.not_eq_true', ← testBit_bit] at ho
      exact ⟨_, he, rfl, fun h => by dsimp only; rw [h, ite_eq_left rfl, ← h]; exact ho, ho,
        fun z hz h => mem_elems.mpr ((H.preds_rep hx _).mpr ⟨z, hz, rfl, h⟩)⟩
  have hreach : ∀ b, (make g).reachable b = true ↔ Reachable g b := by
    intro b
    show (Nat.blt (p b) g.blocks.length && !(at0 (make g).dom (p b)).testBit g.blocks.length) = true ↔ _
    rw [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      rw [key _ (Nat.lt_succ_self _) anyNode (fun x hx => by
        rw [decide_eq_false (Nat.ne_of_lt (H.lt x hx))]; rfl) b (honto b h1)] at h2
      exact Classical.not_not.mp h2
    · intro hr
      have hb := PathIn.last_mem (L := (· ∈ g.labels)) hsucc H.entry_mem hr
      refine ⟨H.lt b hb, fun h2 => ?_⟩
      exact (key _ (Nat.lt_succ_self _) anyNode (fun x hx => by
        rw [decide_eq_false (Nat.ne_of_lt (H.lt x hx))]; rfl) b hb).mp h2 hr
  refine ⟨hreach, fun a b hab => ?_⟩
  change ((make g).reachable b && Nat.blt (p a) g.blocks.length && (at0 (make g).dom (p b)).testBit (p a)) = true at hab
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at hab
  obtain ⟨⟨h1, h2⟩, h3⟩ := hab
  have hr := (hreach b).mp h1
  refine ⟨hr, (key (p a) (Nat.lt_succ_of_lt h2) (except a) (fun x hx => ?_) b (PathIn.last_mem (L := (· ∈ g.labels)) hsucc H.entry_mem hr)).mp h3⟩
  rw [except, bne]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact (H.eq_iff hx (honto a h2)).symm

end DomTable

/-! ## Operands and definitions -/

/-- The ids whose definition must dominate the instruction: everything but labels, and but the operands
of `OpPhi`, which are needed at the end of the parent blocks. -/
def needed (i : Inst) : List Id :=
  i.resultType?.toList ++ match i.op with
    | .OpPhi | .OpBranch | .OpSelectionMerge | .OpLoopMerge => []
    | .OpBranchConditional | .OpSwitch => i.argIds.take 1
    | _ => i.argIds

def defines (is : List Inst) (x : Id) : Prop := ∃ i ∈ is, i.resultId? = some x

instance (is : List Inst) (x : Id) : Decidable (defines is x) := by unfold defines; infer_instance

/-- Ids visible in all of `f`: imports, strings, types, constants, module-scope variables, functions,
and the parameters of `f`. -/
def outerIds (v : ModuleView) (f : Function) : List Id :=
  (v.extInstImports ++ v.sources ++ v.globals ++ f.params).filterMap (·.resultId?) ++
    v.functions.map (·.id)

/-- `x` is available in block `b` after the instructions `pre`. -/
def Available (v : ModuleView) (f : Function) (b : BasicBlock) (pre : List Inst) (x : Id) : Prop :=
  x ∈ outerIds v f ∨ defines pre x ∨
    ∃ d ∈ f.blocks, d.id ≠ b.id ∧ defines d.body x ∧ Dominates (ofFunction f) d.id b.id

/-- The SSA rules for the body of `f`. -/
structure SsaValid (v : ModuleView) (f : Function) : Prop where
  /-- Definitions dominate uses. -/
  uses : ∀ b ∈ f.blocks, Reachable (ofFunction f) b.id → ∀ pre i post,
    b.body ++ [b.terminator] = pre ++ i :: post → ∀ x ∈ needed i, Available v f b pre x
  /-- An `OpPhi` operand is available where control leaves its parent. -/
  phis : ∀ b ∈ f.blocks, Reachable (ofFunction f) b.id → ∀ i ∈ b.body, i.op = .OpPhi →
    ∀ p ∈ pairUp i.argIds, ∀ d ∈ f.blocks, d.id = p.2 → Reachable (ofFunction f) d.id →
      Available v f d d.body p.1

/-- Definition before use at module level. This excludes `OpTypeForwardPointer`, which only physical
addressing needs. -/
def GlobalsOrdered (v : ModuleView) : Prop :=
  ∀ pre i post, v.globals = pre ++ i :: post → ∀ x ∈ i.usedIds,
    defines (v.extInstImports ++ v.sources) x ∨ defines pre x

/-! ## The checker -/

/-- Walk instructions in order; `ok i x seen` decides operand `x`, `seen` holds the results so far. -/
def walkDefs {ε : Type} (args : Inst → List Id) (ok : Id → Bool) (err : Inst → Id → ε) :
    List Inst → IdSet → Except ε Unit
  | [], _ => .ok ()
  | i :: is, seen =>
    match (args i).find? fun x => !(seen.contains x || ok x) with
    | some x => .error (err i x)
    | none => walkDefs args ok err is (match i.resultId? with | some r => seen.add r | none => seen)

theorem walkDefs_ok {ε : Type} {args : Inst → List Id} {ok : Id → Bool} {err : Inst → Id → ε} :
    ∀ {is : List Inst} {seen : IdSet}, walkDefs args ok err is seen = .ok () →
      ∀ pre i post, is = pre ++ i :: post → ∀ x ∈ args i, seen.contains x = true ∨ defines pre x ∨ ok x = true
  | [], _, _, pre, i, post, h => by simp at h
  | j :: is, seen, hc, pre, i, post, h => by
    simp only [walkDefs] at hc
    split at hc
    · cases hc
    rename_i hf
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro x hx
      have := List.find?_eq_none.mp hf x hx
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at this
      rcases this with h | h
      · exact .inl h
      · exact .inr (.inr h)
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro x hx
      rcases walkDefs_ok hc pre i post rfl x hx with h | h | h
      · cases hr : j.resultId? with
        | none => rw [hr] at h; exact .inl h
        | some r =>
          rw [hr] at h
          simp only [IdSet.contains_add, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h
          · exact .inr (.inl ⟨j, by simp, hr⟩)
          · exact .inl h
      · obtain ⟨k, hk, hkx⟩ := h
        exact .inr (.inl ⟨k, by simp [hk], hkx⟩)
      · exact .inr (.inr h)

/-- What the checks of one function look up. -/
structure FnCtx where
  outer  : IdSet
  /-- The block of each result. -/
  home   : IdMap Id
  dom    : DomTable
  blocks : IdMap BasicBlock

/-- Record the results of a block. -/
def addHome (m : IdMap Id) (b : BasicBlock) : IdMap Id :=
  b.body.foldl (fun m i => match i.resultId? with | some x => m.insert x b.id | none => m) m

def FnCtx.make (v : ModuleView) (f : Function) (d : DomTable) : FnCtx where
  outer := IdSet.ofList (outerIds v f)
  home := f.blocks.foldl addHome {}
  dom := d
  blocks := .ofList (f.blocks.map fun b => (b.id, b))

/-- `x` is defined in a block of `f` other than `b` that dominates `b`. -/
def FnCtx.fromBlock (c : FnCtx) (b : Id) (x : Id) : Bool := match c.home.get? x with
  | none => false
  | some h => h != b && c.dom.dominates h b

theorem home_spec {bs : List BasicBlock} {x h : Id} (hh : (bs.foldl addHome {}).get? x = some h) :
    ∃ b ∈ bs, b.id = h ∧ defines b.body x := by
  have inner : ∀ (h' : Id) (l : List Inst) (m : IdMap Id),
      (l.foldl (fun m i => match i.resultId? with | some x => m.insert x h' | none => m) m).get? x = some h →
      (h' = h ∧ defines l x) ∨ m.get? x = some h := by
    intro h' l
    induction l with
    | nil => intro m h; exact .inr h
    | cons i l ih =>
      intro m hm
      rcases ih _ hm with ⟨h1, j, hj, h2⟩ | h1
      · exact .inl ⟨h1, j, by simp [hj], h2⟩
      · dsimp only at h1
        cases hr : i.resultId? with
        | none => rw [hr] at h1; exact .inr h1
        | some y =>
          rw [hr] at h1
          simp only [IdMap.get?_insert] at h1
          split at h1
          · rename_i he; cases h1; exact .inl ⟨rfl, i, by simp, he ▸ hr⟩
          · exact .inr h1
  suffices ∀ (l : List BasicBlock) (m : IdMap Id), (l.foldl addHome m).get? x = some h →
      (∃ b ∈ l, b.id = h ∧ defines b.body x) ∨ m.get? x = some h from (this bs {} hh).resolve_right (by simp)
  intro l
  induction l with
  | nil => intro m h; exact .inr h
  | cons b l ih =>
    intro m hm
    rcases ih _ hm with ⟨c, hc, h1⟩ | h1
    · exact .inl ⟨c, by simp [hc], h1⟩
    · rcases inner b.id b.body m h1 with ⟨h2, h3⟩ | h2
      · exact .inl ⟨b, by simp, h2, h3⟩
      · exact .inr h2

theorem blocks_get {bs : List BasicBlock} (hn : (bs.map (·.id)).Nodup) {d : BasicBlock} (hd : d ∈ bs) :
    (IdMap.ofList (bs.map fun b => (b.id, b))).get? d.id = some d := by
  obtain ⟨h1, h2⟩ := get?_ofList (bs.map fun b => (b.id, b)) d.id
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h2 (by simpa using ⟨d, hd, rfl⟩))
  rw [he]
  obtain ⟨c, hc, h3⟩ := List.mem_map.mp (h1 e he)
  simp only [Prod.mk.injEq] at h3
  obtain ⟨h3, rfl⟩ := h3
  clear h1 h2 he
  induction bs with
  | nil => cases hd
  | cons b bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hd with rfl | h4 <;> rcases List.mem_cons.mp hc with rfl | h5
    · rfl
    · exact absurd (h3 ▸ List.mem_map_of_mem h5) hn.1
    · exact absurd (h3 ▸ List.mem_map_of_mem h4) hn.1
    · exact ih hn.2 h4 h5

def checkFnSsa (v : ModuleView) (f : Function) (d : DomTable) : Except SsaError Unit :=
  let c := FnCtx.make v f d
  let avail (b : Id) (x : Id) : Bool := c.outer.contains x || c.fromBlock b x
  checkAll (fun b => if !c.dom.reachable b.id then .ok () else do
    walkDefs needed (avail b.id) (fun i x => .notDominated f.id b.id i.op x)
      (b.body ++ [b.terminator]) {}
    checkAll (fun i => checkAll (fun p => match c.blocks.get? p.2 with
        | none => .ok ()
        | some d => if !c.dom.reachable d.id || c.outer.contains p.1 || c.home.get? p.1 == some d.id || c.fromBlock d.id p.1 then .ok ()
          else .error (.phiValue f.id b.id p.2 p.1))
      (pairUp i.argIds)) (b.body.filter (·.op == .OpPhi))) f.blocks

def checkFn (v : ModuleView) (f : Function) : Except SsaError Unit :=
  if f.blocks.isEmpty then .ok () else
    let g := ofFunction f
    if checkStructuredCfgFast g then checkFnSsa v f (DomTable.make g) else .error (.cfg f.id (violations g))

def checkGlobals (v : ModuleView) : Except SsaError Unit :=
  let early := v.extInstImports ++ v.sources
  walkDefs (·.usedIds) (fun x => decide (defines early x)) (fun i x => .globalOrder i.op x) v.globals {}

/-- SSA dominance, structured control flow, and definition before use at module level. -/
def checkSsaAndCfg (v : ModuleView) : Except SsaError Unit := do
  checkGlobals v
  checkAll (checkFn v) v.functions

/-! ## Soundness -/

theorem fromBlock_sound {v : ModuleView} {f : Function} {d : DomTable}
    (hd : d.Correct (ofFunction f)) {b x : Id}
    (h : (FnCtx.make v f d).fromBlock b x = true) :
    ∃ e ∈ f.blocks, e.id ≠ b ∧ defines e.body x ∧ Dominates (ofFunction f) e.id b := by
  unfold FnCtx.fromBlock at h
  split at h
  · cases h
  rename_i e he
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨c, hc, rfl, h1⟩ := home_spec he
  exact ⟨c, hc, h.1, h1, hd.dominates _ _ h.2⟩

theorem checkFnSsa_sound {v : ModuleView} {f : Function} {d : DomTable} (hn : (f.blocks.map (·.id)).Nodup)
    (hd : d.Correct (ofFunction f)) (h : checkFnSsa v f d = .ok ()) : SsaValid v f := by
  have hout : ∀ x, (FnCtx.make v f d).outer.contains x = true → x ∈ outerIds v f := by
    intro x hx
    simpa [FnCtx.make, IdSet.contains_ofList] using hx
  have hb := checkAll_ok h
  have hreach : ∀ {b : BasicBlock}, Reachable (ofFunction f) b.id →
      (FnCtx.make v f d).dom.reachable b.id = true := fun hr => (hd.reachable _).mpr hr
  constructor
  · intro b hbm hr pre i post hs x hx
    have h1 := hb b hbm
    simp only [hreach hr, Bool.not_true, Bool.false_eq_true, ite_false, seq_ok] at h1
    rcases walkDefs_ok h1.1 pre i post hs x hx with h | h | h
    · exact Bool.noConfusion (show false = true from h)
    · exact .inr (.inl h)
    · simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl (hout x h)
      · exact .inr (.inr (fromBlock_sound hd h))
  · intro b hbm hr i hi hop p hp e he hep her
    have h1 := hb b hbm
    simp only [hreach hr, Bool.not_true, Bool.false_eq_true, ite_false, seq_ok] at h1
    have h2 := checkAll_ok (checkAll_ok h1.2 i (by simp [hi, hop])) p hp
    have h3 : (FnCtx.make v f d).blocks.get? p.2 = some e := hep ▸ blocks_get hn he
    simp only [h3, hreach her, Bool.not_true, Bool.false_or] at h2
    split at h2
    · rename_i h4
      simp only [Bool.or_eq_true, beq_iff_eq] at h4
      rcases h4 with (h4 | h4) | h4
      · exact .inl (hout _ h4)
      · obtain ⟨c, hc, h5, h6⟩ := home_spec h4
        have := (blocks_get hn hc).symm.trans (h5 ▸ blocks_get hn he)
        cases this
        exact .inr (.inl h6)
      · exact .inr (.inr (fromBlock_sound hd h4))
    · cases h2

theorem checkFn_sound {v : ModuleView} {f : Function} (h : checkFn v f = .ok ()) (hne : f.blocks ≠ []) :
    StructurallyValid (ofFunction f) ∧ SsaValid v f := by
  unfold checkFn at h
  rw [ite_eq_right (by simpa using hne)] at h
  dsimp only at h
  split at h
  · rename_i hc
    have hv := checkStructuredCfgFast_sound _ hc
    have hn : (f.blocks.map (·.id)).Nodup := by
      have := hv.1.nodup
      simpa [Fn.labels, ofFunction, ofBasicBlock, Function.comp_def] using this
    exact ⟨hv, checkFnSsa_sound hn (DomTable.make_correct hv.1) h⟩
  · cases h

theorem checkGlobals_sound {v : ModuleView} (h : checkGlobals v = .ok ()) : GlobalsOrdered v := by
  intro pre i post hs x hx
  rcases walkDefs_ok h pre i post hs x hx with h | h | h
  · exact Bool.noConfusion (show false = true from h)
  · exact .inr h
  · exact .inl (by simpa using h)

/-- **Acceptance means valid SSA and structured control flow**, for every function of the module: the
definition of each operand dominates its use, along all paths of branches; each `OpPhi`
operand is available at the end of its parent; the control-flow graph obeys every rule of the POPL 2023
model, which includes that an `OpPhi` lists each predecessor exactly once. -/
theorem checkSsaAndCfg_sound {v : ModuleView} (h : checkSsaAndCfg v = .ok ()) :
    GlobalsOrdered v ∧ ∀ f ∈ v.functions, f.blocks ≠ [] →
      StructurallyValid (ofFunction f) ∧ SsaValid v f := by
  simp only [checkSsaAndCfg, seq_ok] at h
  exact ⟨checkGlobals_sound h.1, fun f hf hne => checkFn_sound (checkAll_ok h.2 f hf) hne⟩

/-- Every `OpPhi` of an accepted function lists each predecessor exactly once. -/
theorem phi_parents_exact {v : ModuleView} (h : checkSsaAndCfg v = .ok ()) {f : Function}
    (hf : f ∈ v.functions) (hne : f.blocks ≠ []) : phisComplete (ofFunction f) :=
  ((checkSsaAndCfg_sound h).2 f hf hne).1.1.phis

#leanspv_verify_axioms DomTable.make_correct
#leanspv_verify_axioms Dominates.of_sdom
#leanspv_verify_axioms checkSsaAndCfg_sound
#leanspv_verify_axioms phi_parents_exact

end LeanSpv.Lift
