import LeanSpv.Lift.Decorations
import LeanSpv.Cfg.OfModule

/-!
# SSA dominance, typing and structured control flow (`LeanSpv.Lift.SsaValidate`)

What `LeanSpv.Binary.validate` leaves open. `checkSsaAndCfg` accepts a module when

* every id in the global section is defined before it is used;
* every function body satisfies `Cfg.checkStructuredCfg`;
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

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Cfg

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

/-- Reachable blocks, and for each block `a` those reachable without passing `a`. -/
structure DomTable where
  reach : List Id
  avoid : Std.HashMap Id (List Id)

namespace DomTable

def reachable (t : DomTable) (b : Id) : Bool := t.reach.contains b
def dominates (t : DomTable) (a b : Id) : Bool := t.reachable b && match t.avoid[a]? with
  | some l => !l.contains b
  | none => false

/-- The table has the meaning its fields are given. -/
structure Correct (g : Fn ι) (t : DomTable) : Prop where
  reachable : ∀ b, t.reachable b = true ↔ Reachable g b
  dominates : ∀ a b, t.dominates a b = true → Dominates g a b

/-- Tabulate; `none` if a closure ran out of fuel, which it has enough of. -/
def make (g : Fn ι) : Option DomTable :=
  let next := DomInfo.viaTable (g.labels.map fun a => (a, g.succs a)) g.succs
  let fuel := DomInfo.fuel g
  let closed (ok : Id → Bool) (l : List Id) := closedFrom next ok g.entry l
  let reach := reachList next anyNode fuel g.entry
  let rec go : List Id → Std.HashMap Id (List Id) → Option (Std.HashMap Id (List Id))
    | [], m => some m
    | a :: as, m =>
      let l := reachList next (except a) fuel g.entry
      if closed (except a) l then go as (m.insert a l) else none
  if closed anyNode reach then (go g.labels {}).map (⟨reach, ·⟩) else none

theorem make_correct {g : Fn ι} {t : DomTable} (h : make g = some t) : t.Correct g := by
  unfold make at h
  simp only [DomInfo.viaTable_eq] at h
  split at h
  · rename_i hc
    rw [Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    have hr : ∀ b, (reachList g.succs anyNode (DomInfo.fuel g) g.entry).contains b = true ↔
        Reachable g b := fun b => by
      rw [List.contains_iff_mem]; exact mem_reachList_iff hc
    have key : ∀ (as : List Id) (m₀ m : Std.HashMap Id (List Id)),
        make.go g g.succs (DomInfo.fuel g) (fun ok l => closedFrom g.succs ok g.entry l) as m₀ = some m →
        (∀ (a : Id) (l : List Id), m₀[a]? = some l → ∀ b, b ∈ l ↔ PathIn g.succs (except a) g.entry b) →
        ∀ (a : Id) (l : List Id), m[a]? = some l → ∀ b, b ∈ l ↔ PathIn g.succs (except a) g.entry b := by
      intro as
      induction as with
      | nil => intro m₀ m h h0; simp only [make.go, Option.some.injEq] at h; exact h ▸ h0
      | cons a as ih =>
        intro m₀ m h h0
        simp only [make.go] at h
        split at h
        · rename_i hca
          refine ih _ _ h fun a' l hl b => ?_
          rw [Std.HashMap.getElem?_insert] at hl
          split at hl
          · rename_i he
            cases hl; rw [← (beq_iff_eq.mp he)]; exact mem_reachList_iff hca
          · exact h0 a' l hl b
        · cases h
    refine ⟨hr, fun a b hab => ?_⟩
    simp only [dominates, Bool.and_eq_true] at hab
    refine ⟨(hr b).mp hab.1, fun hp => ?_⟩
    have h2 := hab.2
    split at h2
    · rename_i l hl
      have := (key _ _ _ hm (by simp) a l hl b).mpr hp
      simp [this] at h2
    · cases h2
  · cases h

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
    List Inst → Std.HashSet Id → Except ε Unit
  | [], _ => .ok ()
  | i :: is, seen =>
    match (args i).find? fun x => !(seen.contains x || ok x) with
    | some x => .error (err i x)
    | none => walkDefs args ok err is (match i.resultId? with | some r => seen.insert r | none => seen)

theorem walkDefs_ok {ε : Type} {args : Inst → List Id} {ok : Id → Bool} {err : Inst → Id → ε} :
    ∀ {is : List Inst} {seen : Std.HashSet Id}, walkDefs args ok err is seen = .ok () →
      ∀ pre i post, is = pre ++ i :: post → ∀ x ∈ args i, x ∈ seen ∨ defines pre x ∨ ok x = true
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
      · exact .inl (Std.HashSet.mem_iff_contains.mpr h)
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
          simp only [Std.HashSet.mem_insert, beq_iff_eq] at h
          rcases h with rfl | h
          · exact .inr (.inl ⟨j, by simp, hr⟩)
          · exact .inl h
      · obtain ⟨k, hk, hkx⟩ := h
        exact .inr (.inl ⟨k, by simp [hk], hkx⟩)
      · exact .inr (.inr h)

/-- What the checks of one function look up. -/
structure FnCtx where
  outer  : Std.HashSet Id
  /-- The block of each result. A hint: `fromBlock` checks every answer. -/
  home   : Std.HashMap Id BasicBlock
  dom    : DomTable

def FnCtx.make (v : ModuleView) (f : Function) (d : DomTable) : FnCtx where
  outer := .ofList (outerIds v f)
  home := f.blocks.foldl (fun m b => b.body.foldl (fun m i =>
    match i.resultId? with | some x => m.insert x b | none => m) m) {}
  dom := d

/-- `x` is defined in a block of `f` other than `b` that dominates `b`. -/
def FnCtx.fromBlock (c : FnCtx) (labels : Std.HashMap Id BasicBlock) (b : Id) (x : Id) : Bool :=
  match c.home[x]? with
  | none => false
  | some h => match labels[h.id]? with
    | none => false
    | some d => d.id != b && c.dom.dominates d.id b && decide (defines d.body x)

/-- Blocks by label, as a hint table whose entries are blocks of the list. -/
def labelMap (bs : List BasicBlock) : Std.HashMap Id BasicBlock := .ofList (bs.map fun b => (b.id, b))

theorem labelMap_mem {bs : List BasicBlock} {l : Id} {b : BasicBlock} (h : (labelMap bs)[l]? = some b) :
    b ∈ bs := by
  unfold labelMap at h
  suffices ∀ (bs' : List BasicBlock) (m : Std.HashMap Id BasicBlock), (∀ b ∈ bs', b ∈ bs) →
      (∀ (l : Id) (b : BasicBlock), m[l]? = some b → b ∈ bs) →
      ∀ (l : Id) (b : BasicBlock), (m.insertMany (bs'.map fun b => (b.id, b)))[l]? = some b → b ∈ bs by
    exact this bs {} (fun _ h => h) (by simp) l b (by simpa [Std.HashMap.ofList_eq_insertMany_empty] using h)
  intro bs'
  induction bs' with
  | nil => intro m _ hm l b h; exact hm l b (by simpa using h)
  | cons c cs ih =>
    intro m hb hm l b h
    rw [List.map_cons, Std.HashMap.insertMany_cons] at h
    refine ih _ (fun b hb' => hb b (by simp [hb'])) (fun l b h => ?_) l b h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · cases h; exact hb c (by simp)
    · exact hm l b h

def checkFnSsa (v : ModuleView) (f : Function) (d : DomTable) : Except SsaError Unit :=
  let c := FnCtx.make v f d
  let labels := labelMap f.blocks
  let avail (b : Id) (x : Id) : Bool := c.outer.contains x || c.fromBlock labels b x
  checkAll (fun b => if !c.dom.reachable b.id then .ok () else do
    walkDefs needed (avail b.id) (fun i x => .notDominated f.id b.id i.op x)
      (b.body ++ [b.terminator]) {}
    checkAll (fun i => checkAll (fun p => checkAll (fun d =>
        if d.id = p.2 ∧ c.dom.reachable d.id = true ∧ ¬ (avail d.id p.1 = true ∨ defines d.body p.1)
        then .error (.phiValue f.id b.id p.2 p.1) else .ok ()) f.blocks)
      (pairUp i.argIds)) (b.body.filter (·.op == .OpPhi))) f.blocks

def checkFn (v : ModuleView) (f : Function) : Except SsaError Unit :=
  if f.blocks.isEmpty then .ok () else
    let g := ofFunction f
    let d := DomInfo.compute g
    if checkWith g d then match DomTable.make g with
      | some t => checkFnSsa v f t
      | none => .error (.cfg f.id ["dominance not computed"])
    else .error (.cfg f.id (violationsFor g d))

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
    (h : (FnCtx.make v f d).fromBlock (labelMap f.blocks) b x = true) :
    ∃ e ∈ f.blocks, e.id ≠ b ∧ defines e.body x ∧ Dominates (ofFunction f) e.id b := by
  unfold FnCtx.fromBlock at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i e he
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨e, labelMap_mem he, h.1.1, h.2, hd.dominates _ _ h.1.2⟩

theorem checkFnSsa_sound {v : ModuleView} {f : Function} {d : DomTable}
    (hd : d.Correct (ofFunction f)) (h : checkFnSsa v f d = .ok ()) : SsaValid v f := by
  have hout : ∀ x, (FnCtx.make v f d).outer.contains x = true → x ∈ outerIds v f := by
    intro x hx
    simpa [FnCtx.make] using hx
  have hb := checkAll_ok h
  have hreach : ∀ {b : BasicBlock}, Reachable (ofFunction f) b.id →
      (FnCtx.make v f d).dom.reachable b.id = true := fun hr => (hd.reachable _).mpr hr
  constructor
  · intro b hbm hr pre i post hs x hx
    have h1 := hb b hbm
    simp only [hreach hr, Bool.not_true, Bool.false_eq_true, ite_false, seq_ok] at h1
    rcases walkDefs_ok h1.1 pre i post hs x hx with h | h | h
    · simp at h
    · exact .inr (.inl h)
    · simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl (hout x h)
      · exact .inr (.inr (fromBlock_sound hd h))
  · intro b hbm hr i hi hop p hp e he hep her
    have h1 := hb b hbm
    simp only [hreach hr, Bool.not_true, Bool.false_eq_true, ite_false, seq_ok] at h1
    have h2 := checkAll_ok (checkAll_ok (checkAll_ok h1.2 i (by simp [hi, hop])) p hp) e he
    split at h2
    · cases h2
    rename_i hn
    have h3 : _ ∨ _ := Classical.not_not.mp fun hx => hn ⟨hep, hreach her, hx⟩
    rcases h3 with h3 | h3
    · simp only [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · exact .inl (hout _ h3)
      · exact .inr (.inr (fromBlock_sound hd h3))
    · exact .inr (.inl h3)

theorem checkFn_sound {v : ModuleView} {f : Function} (h : checkFn v f = .ok ()) (hne : f.blocks ≠ []) :
    StructurallyValid (ofFunction f) ∧ SsaValid v f := by
  unfold checkFn at h
  rw [ite_eq_right (by simpa using hne)] at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · rename_i ht
      exact ⟨checkStructuredCfg_sound _ hc, checkFnSsa_sound (DomTable.make_correct ht) h⟩
    · cases h
  · cases h

theorem checkGlobals_sound {v : ModuleView} (h : checkGlobals v = .ok ()) : GlobalsOrdered v := by
  intro pre i post hs x hx
  rcases walkDefs_ok h pre i post hs x hx with h | h | h
  · simp at h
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
