import LeanSpv.Lift.Run

/-!
# The executor follows the semantics (`LeanSpv.Lift.RunSound`)

`run_sound`: when the executor of `LeanSpv.Lift.Run` finishes a workgroup of a lifted kernel that is one
subgroup, its final memory is that of an `SSO` execution from the kernel's initial state, in which every
lane has returned and nothing was undefined. With several subgroups `runSubgroup_sound` says the same of
each stretch between workgroup barriers.

The central fact is `execInstr_frame`: an instruction reads only the registers `Instr.uses` lists, so its
result on a lane that shows just those is its result on the whole lane.
-/

namespace LeanSpv.Lift

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt

/-! ## Instructions read the registers they name -/

/-- Results of a step from `th`, and from `th` with registers `R` instead: the same but for those. -/
def Framed (th : Thread) (R : List (Id × Value)) :
    Res (Thread × Mem × List Proto) → Res (Thread × Mem × List Proto) → Prop
  | .ub r, .ub r' => r = r'
  | .ok a, .ok b => ∃ defs, a.1.regs = defs ++ th.regs ∧ b.1 = { a.1 with regs := defs ++ R } ∧ b.2 = a.2
  | _, _ => False

theorem Framed.bind {α : Type} {th : Thread} {R : List (Id × Value)} (x : Res α)
    {f g : α → Res (Thread × Mem × List Proto)} (h : ∀ a, Framed th R (f a) (g a)) :
    Framed th R (x >>= f) (x >>= g) := by
  cases x with
  | ok a => exact h a
  | ub r => exact rfl

section
variable {th : Thread} {R : List (Id × Value)}

theorem get_frame {r : Id} (h : R.lookup r = th.regs.lookup r) :
    ({ th with regs := R } : Thread).get r = th.get r := by simp [Thread.get, h]

theorem getS_frame {r : Id} (h : R.lookup r = th.regs.lookup r) :
    ({ th with regs := R } : Thread).getS r = th.getS r := by simp [Thread.getS, get_frame h]

theorem getAll_frame : ∀ {rs : List Id}, (∀ r ∈ rs, R.lookup r = th.regs.lookup r) →
    ({ th with regs := R } : Thread).getAll rs = th.getAll rs
  | [], _ => rfl
  | r :: rs, h => by
    have ih := getAll_frame (rs := rs) fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [Thread.getAll, get_frame (h r (by simp)), ih]

theorem chain_frame : ∀ {is : List PtrIndex} {off : Nat}, (∀ x ∈ is, R.lookup x.idx = th.regs.lookup x.idx) →
    ({ th with regs := R } : Thread).chain is off = th.chain is off
  | [], _, _ => rfl
  | x :: is, off, h => by
    simp only [Thread.chain, getS_frame (h x (by simp))]
    congr 1; funext v
    congr 1; funext i
    split
    · exact chain_frame fun y hy => h y (by simp [hy])
    · rfl

theorem loadAll_frame {mode : MemMode} {rv : Oracle} {mem : Mem} {p : Ptr} {acc : Access} : ∀ l : MemLayout,
    loadAll mode rv { th with regs := R } mem p acc l = loadAll mode rv th mem p acc l
  | [] => rfl
  | x :: l => by simp only [loadAll, loadAll_frame l]; rfl

theorem storeAll_frame {p : Ptr} {acc : Access} : ∀ (l : MemLayout) (xs : List Scalar) (th : Thread) (mem : Mem),
    storeAll p acc l xs { th with regs := R } mem = storeAll p acc l xs th mem
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: l, s :: xs, th, mem => by
    simp only [storeAll]
    congr 1; funext v
    show (storeCell th mem (p.member x) v >>= _) = _
    congr 1; funext ms
    rw [show ({ th with regs := R, priv := ms.1 } : Thread) = { { th with priv := ms.1 } with regs := R } from rfl,
      storeAll_frame l xs]

theorem execInstr_frame {rv : Oracle} {mem : Mem} {i : Instr}
    (h : ∀ r ∈ Instr.uses i, R.lookup r = th.regs.lookup r) :
    Framed th R (execInstr .sc rv th mem i) (execInstr .sc rv { th with regs := R } mem i) := by
  have leaf : ∀ (r : Id) (v : Value) (m : Mem) (e : List Proto),
      Framed th R (.ok (th.def_ r v, m, e)) (.ok (({ th with regs := R } : Thread).def_ r v, m, e)) :=
    fun r v m e => ⟨[(r, v)], rfl, rfl, rfl⟩
  have priv : ∀ (q : Mem) (r : Id) (v : Value) (m : Mem) (e : List Proto),
      Framed th R (.ok (({ th with priv := q } : Thread).def_ r v, m, e))
        (.ok (({ th with regs := R, priv := q } : Thread).def_ r v, m, e)) :=
    fun q r v m e => ⟨[(r, v)], rfl, rfl, rfl⟩
  cases i <;> simp only [Instr.uses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h <;>
    simp only [execInstr]
  case undef => exact leaf ..
  case «variable» => split <;> first | exact priv .. | exact rfl
  case bin =>
    rw [get_frame h.1, get_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case un => rw [get_frame h]; exact .bind _ fun _ => .bind _ fun _ => leaf ..
  case select =>
    rw [getS_frame h.1]
    refine .bind _ fun _ => .bind _ fun c => ?_
    cases c
    · simp only [Bool.false_eq_true, ite_false, get_frame h.2.2]; exact .bind _ fun _ => leaf ..
    · simp only [ite_true, get_frame h.2.1]; exact .bind _ fun _ => leaf ..
  case uMulExtended =>
    rw [getS_frame h.1, getS_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case compositeConstruct =>
    rw [getAll_frame h]
    exact .bind _ fun _ => .bind _ fun _ => leaf ..
  case compositeExtract =>
    rw [get_frame h]
    refine .bind _ fun v => ?_
    cases v with
    | scalar => exact rfl
    | comp => exact .bind _ fun _ => leaf ..
  case accessChain =>
    rw [getS_frame h.1, getS_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case ptrChain =>
    rw [getS_frame h.1]
    refine .bind _ fun _ => .bind _ fun _ => ?_
    rw [chain_frame h.2]
    exact .bind _ fun _ => leaf ..
  case arrayLength =>
    rw [getS_frame h]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case bitFieldInsert =>
    rw [getS_frame h.1, getS_frame h.2.1, getS_frame h.2.2.1, getS_frame h.2.2.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case bitFieldExtract =>
    rw [getS_frame h.1, getS_frame h.2.1, getS_frame h.2.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case load =>
    rw [getS_frame h]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case store =>
    rw [getS_frame h.1, getS_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      ⟨[], rfl, rfl, rfl⟩
  case atomicRmw =>
    rw [getS_frame h.1, getS_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      .bind _ fun _ => priv ..
  case atomicCompareExchange =>
    rw [getS_frame h.1, getS_frame h.2.1, getS_frame h.2.2]
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      .bind _ fun _ => .bind _ fun _ => ?_
    split
    · exact .bind _ fun _ => priv ..
    · exact leaf ..
  case memoryBarrier => exact ⟨[], rfl, rfl, rfl⟩
  case loadComposite =>
    rw [getS_frame h]
    refine .bind _ fun _ => .bind _ fun _ => ?_
    rw [loadAll_frame (R := R) (th := th)]
    exact .bind _ fun _ => leaf ..
  case storeComposite =>
    rw [getS_frame h.1, get_frame h.2]
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
    rw [storeAll_frame (R := R) _ _ th]
    exact .bind _ fun _ => ⟨[], rfl, rfl, rfl⟩
  case copyMemory =>
    rw [getS_frame h.1, getS_frame h.2]
    refine .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => ?_
    rw [loadAll_frame (R := R) (th := th)]
    refine .bind _ fun _ => ?_
    rw [storeAll_frame (R := R) _ _ th]
    exact .bind _ fun _ => ⟨[], rfl, rfl, rfl⟩
  case copyObject => rw [get_frame h]; exact .bind _ fun _ => leaf ..
  case bitcast => rw [get_frame h]; exact .bind _ fun _ => .bind _ fun _ => leaf ..
  case compositeInsert =>
    rw [getS_frame h.1, get_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case vectorShuffle =>
    rw [get_frame h.1, get_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case vectorExtractDynamic =>
    rw [get_frame h.1, getS_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case vectorInsertDynamic =>
    rw [get_frame h.1, getS_frame h.2.1, getS_frame h.2.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
      .bind _ fun _ => leaf ..
  case wide =>
    rw [get_frame h.1, get_frame h.2]
    exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => leaf ..
  case convertUToPtr => rw [getS_frame h]; exact .bind _ fun _ => .bind _ fun _ => leaf ..
  case convertPtrToU =>
    rw [getS_frame h]
    refine .bind _ fun _ => .bind _ fun _ => ?_
    split
    · exact leaf ..
    · exact rfl
  case call =>
    simp only [Thread.enter]
    rw [getAll_frame h]
    cases th.getAll _ with
    | ub r => exact rfl
    | ok vs =>
      simp only [Res.ok_bind]
      split
      · exact rfl
      · exact ⟨_, rfl, rfl, rfl⟩
  all_goals exact rfl

theorem leave_frame (v : Option Value) :
    (∃ r, th.leave v = .ub r ∧ ({ th with regs := R } : Thread).leave v = .ub r) ∨
      ∃ t defs, th.leave v = .ok t ∧ t.regs = defs ++ th.regs ∧
        ({ th with regs := R } : Thread).leave v = .ok { t with regs := defs ++ R } := by
  unfold Thread.leave
  simp only
  cases th.calls with
  | nil => cases v with
    | none => exact .inr ⟨_, [], rfl, rfl, rfl⟩
    | some v => exact .inl ⟨_, rfl, rfl⟩
  | cons c cs =>
    simp only
    cases c.ret with
    | none => exact .inr ⟨_, [], rfl, rfl, rfl⟩
    | some r => cases v with
      | none => exact .inl ⟨_, rfl, rfl⟩
      | some v => exact .inr ⟨_, [(r, v)], rfl, rfl, rfl⟩

theorem execTerm_frame {b : Block Instr} (h : ∀ r ∈ termUses b.term, R.lookup r = th.regs.lookup r) :
    (∃ r, execTerm th b = .ub r ∧ execTerm { th with regs := R } b = .ub r) ∨
      ∃ t defs, execTerm th b = .ok t ∧ t.regs = defs ++ th.regs ∧
        execTerm { th with regs := R } b = .ok { t with regs := defs ++ R } := by
  unfold execTerm
  cases ht : b.term <;> rw [ht] at h <;> simp only [termUses, List.mem_singleton, forall_eq] at h <;> simp only
  case branch => exact .inr ⟨_, [], rfl, rfl, rfl⟩
  case return_ => exact leave_frame none
  case returnVal =>
    rw [get_frame h]
    cases th.get _ with
    | ub r => exact .inl ⟨r, rfl, rfl⟩
    | ok v => exact leave_frame (some v)
  case unreachable => exact .inl ⟨_, rfl, rfl⟩
  case branchCond =>
    rw [getS_frame h]
    cases th.getS _ with
    | ub r => exact .inl ⟨r, rfl, rfl⟩
    | ok s => cases hs : s.asBool with
      | ub r => exact .inl ⟨r, by simp [hs], by simp [hs]⟩
      | ok c =>
        simp only [Res.ok_bind, hs]
        exact .inr ⟨_, [], rfl, rfl, rfl⟩
  case switch =>
    rw [getS_frame h]
    cases th.getS _ with
    | ub r => exact .inl ⟨r, rfl, rfl⟩
    | ok s => cases hs : s.takes with
      | ub r => exact .inl ⟨r, by simp [hs], by simp [hs]⟩
      | ok c =>
        simp only [Res.ok_bind, hs]
        exact .inr ⟨_, [], rfl, rfl, rfl⟩

theorem phis_frame : ∀ {ps : List Phi},
    (∀ r ∈ FastLane.phiUses th.prev ps, R.lookup r = th.regs.lookup r) →
    ({ th with regs := R } : Thread).phis ps = th.phis ps
  | [], _ => rfl
  | p :: ps, h => by
    simp only [Thread.phis]
    cases hp : p.incoming.find? (·.2 == th.prev) with
    | none => rfl
    | some src =>
      have h1 : R.lookup src.1 = th.regs.lookup src.1 := h _ (by simp [FastLane.phiUses, hp])
      have h2 := phis_frame (ps := ps) fun r hr => h r (by
        simp only [FastLane.phiUses, List.filterMap_cons, hp, Option.map_some] at hr ⊢
        exact List.mem_cons_of_mem _ hr)
      simp only [Res.ofOption_some, Res.ok_bind, get_frame h1, h2]

end

/-! ## Lanes -/

/-- The table of `l` holds what the register list of `th` does, and all else is equal. -/
structure Rep (l : FastLane) (th : Thread) : Prop where
  running : l.running = th.running
  dyn : l.dyn = th.dyn
  pc : l.pc = th.pc
  prev : l.prev = th.prev
  stack : l.stack = th.stack
  priv : l.priv = th.priv
  po : l.po = th.po
  launched : l.launched = th.launched
  calls : l.calls = th.calls
  retired : l.retired = th.retired
  regs : ∀ r, th.regs.lookup r = l.regs[r]?

theorem lookup_view (m : Std.HashMap Id Value) : ∀ (ids : List Id) (r : Id), r ∈ ids →
    (ids.filterMap fun q => (m[q]?).map (q, ·)).lookup r = m[r]?
  | [], _, h => by cases h
  | q :: ids, r, h => by
    rw [List.filterMap_cons]
    by_cases hq : r = q
    · subst hq
      cases hm : m[r]? with
      | some v => simp
      | none =>
        simp only [Option.map_none]
        by_cases hr : r ∈ ids
        · rw [lookup_view m ids r hr, hm]
        · rw [List.lookup_eq_none_iff]
          intro p hp
          simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
          obtain ⟨q, h1, v, -, rfl⟩ := hp
          simp only [bne_iff_ne, ne_eq]
          rintro rfl; exact hr h1
    · have hr : r ∈ ids := (List.mem_cons.mp h).resolve_left hq
      cases hm : m[q]? with
      | none => simp only [Option.map_none]; exact lookup_view m ids r hr
      | some v =>
        simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hq]
        exact lookup_view m ids r hr

theorem lookup_define (m : Std.HashMap Id Value) (R : List (Id × Value)) (h : ∀ r, R.lookup r = m[r]?) :
    ∀ (new : List (Id × Value)) (r : Id), (new ++ R).lookup r = (FastLane.define m new)[r]?
  | [], r => h r
  | (q, v) :: new, r => by
    simp only [FastLane.define, List.foldr_cons, List.cons_append, List.lookup_cons]
    rw [Std.HashMap.getElem?_insert]
    by_cases hq : r = q
    · subst hq; simp
    · rw [beq_eq_false_iff_ne.mpr hq, ite_eq_right (by simpa using fun e => hq e.symm)]
      exact lookup_define m R h new r

theorem Rep.eq {l : FastLane} {th : Thread} (h : Rep l th) (ids : List Id) :
    th = { l.view ids with regs := th.regs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h7a, h7b, h7c, -⟩ := h
  cases th; simp_all [FastLane.view]

theorem Rep.seen {l : FastLane} {th : Thread} (h : Rep l th) (ids : List Id) :
    ∀ r ∈ ids, th.regs.lookup r = (l.view ids).regs.lookup r := fun r hr => by
  rw [h.regs r]; exact (lookup_view l.regs ids r hr).symm

theorem Rep.absorb {l : FastLane} {th : Thread} (h : Rep l th) {ids : List Id} {t : Thread}
    {defs : List (Id × Value)} (ht : t.regs = defs ++ (l.view ids).regs) :
    Rep (l.absorb (l.view ids).regs.length t) { t with regs := defs ++ th.regs } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r => ?_⟩
  have : t.regs.take (t.regs.length - (l.view ids).regs.length) = defs := by
    rw [ht]; simp
  simp only [FastLane.absorb, this]
  exact lookup_define _ _ h.regs defs r

/-- The table of blocks agrees with `Fn.block?`. -/
theorem fastProg_get (p : Prog) (l : Id) :
    (FastProg.of p)[l]? = (p.block? l).map fun b => ⟨b, b.body.toArray⟩ := by
  unfold FastProg.of Fn.block?
  have : ∀ (bs : List (Block Instr)) (m : FastProg),
      (bs.foldl (fun m b => m.insertIfNew b.label ⟨b, b.body.toArray⟩) m)[l]? =
        (m[l]?).or ((bs.find? (·.label == l)).map fun b => ⟨b, b.body.toArray⟩) := by
    intro bs
    induction bs with
    | nil => intro m; simp
    | cons b bs ih =>
      intro m
      rw [List.foldl_cons, ih, Std.HashMap.getElem?_insertIfNew, List.find?_cons]
      by_cases hb : b.label = l
      · subst hb
        by_cases hm : b.label ∈ m
        · simp [hm]
        · simp [hm]
      · simp [beq_eq_false_iff_ne.mpr hb]
  rw [this]; simp

section
variable {prog : Prog} {l : FastLane} {th : Thread} {mem : Mem}

/-- A step of the executor is a step of the semantics. -/
theorem exec_sound (h : Rep l th) {l' : FastLane} {mem' : Mem} {ev : List Proto}
    (he : l.exec (FastProg.of prog) mem = .ok (l', mem', ev)) :
    ∃ th', laneExec prog .sc 0 th mem = .ok (th', mem', ev) ∧ Rep l' th' := by
  unfold FastLane.exec at he
  rw [fastProg_get, h.dyn] at he
  cases hb : prog.block? th.dyn.label with
  | none => rw [hb] at he; cases he
  | some b =>
    rw [hb] at he
    simp only [Option.map_some] at he
    unfold laneExec siteAt
    rw [hb, ← h.pc]
    cases hpc : l.pc with
    | zero =>
      rw [hpc] at he
      simp only at he ⊢
      have hs := h.seen (FastLane.phiUses l.prev b.phis)
      have hf := phis_frame (th := l.view (FastLane.phiUses l.prev b.phis)) (R := th.regs) (ps := b.phis) hs
      rw [← h.eq] at hf
      rw [hf]
      split at he
      · cases he
      · rename_i vs hvs
        rw [hvs]
        cases he
        refine ⟨_, rfl, ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h7a, h7b, h7c, h8⟩ := h
        exact ⟨h1, rfl, rfl, h4, h5, h6, h7, h7a, h7b, h7c, fun r => lookup_define _ _ h8 vs r⟩
    | succ k =>
      rw [hpc] at he
      simp only at he ⊢
      split at he
      · rename_i hk
        have hk' : k < b.body.length := by simpa using hk
        rw [List.getElem?_eq_getElem hk']
        simp only
        have hi : b.body.toArray[k] = b.body[k] := by simp
        rw [hi] at he
        have hf := execInstr_frame (th := l.view (Instr.uses b.body[k])) (R := th.regs) (rv := 0) (mem := mem)
          (h.seen _)
        rw [← h.eq] at hf
        split at he
        · cases he
        · rename_i t m e ht
          rw [ht] at hf
          cases hr : execInstr .sc 0 th mem b.body[k] with
          | ub r => rw [hr] at hf; cases hf
          | ok a =>
            rw [hr] at hf
            obtain ⟨defs, h1, h2, h3⟩ := hf
            cases he
            obtain ⟨a1, a2⟩ := a
            simp only at h2 h3
            subst h2 h3
            exact ⟨_, rfl, h.absorb h1⟩
      · split at he
        · rename_i hk1 hk2
          have hk' : k = b.body.length := by simpa using hk2
          subst hk'
          rw [List.getElem?_eq_none (Nat.le_refl _)]
          simp only [ite_true]
          have hf := execTerm_frame (th := l.view (termUses b.term)) (R := th.regs) (b := b) (h.seen _)
          rw [← h.eq] at hf
          rcases hf with ⟨r, h1, -⟩ | ⟨t, defs, h1, h2, h3⟩
          · rw [h1] at he; cases he
          · rw [h1] at he
            cases he
            refine ⟨_, by rw [h3]; rfl, ?_⟩
            exact h.absorb h2
        · cases he

theorem atGroup_eq (h : Rep l th) (i : Instr) : l.atGroup (FastProg.of prog) = some i ↔
    ∃ b, siteAt prog th.dyn.label th.pc = some (.instr b i) ∧ i.cls = .subgroup := by
  unfold FastLane.atGroup siteAt
  rw [fastProg_get, h.dyn, h.pc]
  cases prog.block? th.dyn.label with
  | none => simp
  | some b =>
    cases th.pc with
    | zero => simp
    | succ k =>
      simp only [Option.map_some, List.getElem?_toArray]
      cases hk : b.body[k]? with
      | none => simp only [reduceCtorEq, false_iff]; rintro ⟨_, h, _⟩; split at h <;> cases h
      | some j =>
        by_cases hj : j.cls = .subgroup
        · simp only [hj, ite_true, Option.some.injEq, Site.instr.injEq]
          exact ⟨fun h => ⟨b, ⟨rfl, h⟩, h ▸ hj⟩, fun ⟨_, h, _⟩ => h.2⟩
        · simp only [hj, ite_false, reduceCtorEq, Option.some.injEq, Site.instr.injEq, false_iff]
          rintro ⟨_, ⟨_, rfl⟩, h⟩; exact hj h

end

/-! ## Subgroups -/

/-- The executor's state stands for the state `c` of the semantics. -/
structure RepCore {n : Nat} (s : FastState) (c : Core n) : Prop where
  size : s.lanes.size = n
  lanes : ∀ t : Fin n, ∃ l, s.lanes[t.val]? = some l ∧ Rep l (c.threads t)
  mem : s.mem = c.mem
  ub : c.ub = none

section
variable {n : Nat} {env : Env} {prog : Prog}

/-- The lane after a step that emitted `ev`. -/
def counted (th : Thread) (ev : List Proto) : Thread := { th with po := th.po + ev.length }

theorem laneStep_eq (hm : env.memMode = .sc) {c : Core n} {t : Fin n} {th' : Thread} {mem' : Mem}
    {ev : List Proto} (hx : laneExec prog .sc 0 (c.threads t) c.mem = .ok (th', mem', ev)) :
    ∃ e, laneStep env prog t 0 c =
      ({ c with threads := setLane c.threads t (counted th' ev), mem := mem' }, e) := by
  unfold laneStep
  simp only [hm, hx]
  exact ⟨_, rfl⟩

/-- One `SSO` step of a lane. -/
theorem lane_choice (hm : env.memMode = .sc) {s : State n} {t : Fin n} (hub : s.core.ub = none)
    (hr : (s.core.threads t).running = true)
    (hc : classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc ≠ .subgroup) {th' : Thread} {mem' : Mem}
    {ev : List Proto} (hx : laneExec prog .sc 0 (s.core.threads t) s.core.mem = .ok (th', mem', ev)) :
    ∃ e, step SSO env prog s (.lane t 0) = some ({ s with core := { s.core with
      threads := setLane s.core.threads t (counted th' ev), mem := mem' } }, e) := by
  have hmode : SSO.mode (classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc) = .independent := by
    revert hc; cases classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc <;>
      simp [SSO, SimtStepPolicy.mode]
  obtain ⟨e, he⟩ := laneStep_eq (env := env) hm hx
  refine ⟨e, ?_⟩
  simp only [step]
  rw [ite_eq_left (by simp [hub, hr, hmode, Mode.laneOk]), he]

theorem laneLoop_sound (hm : env.memMode = .sc) {t : Fin n} : ∀ {fuel : Nat} {l l' : FastLane} {mem mem' : Mem}
    {k k' : Nat} {s : State n}, laneLoop (FastProg.of prog) fuel l mem k = .ok (l', mem', k') →
    Rep l (s.core.threads t) → mem = s.core.mem → s.core.ub = none →
    ∃ tr th', Simt.Exec SSO env prog s tr { s with core := { s.core with
      threads := setLane s.core.threads t th', mem := mem' } } ∧ Rep l' th'
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | fuel + 1, l, l', mem, mem', k, k', s, h, hrep, hmem, hub => by
    simp only [laneLoop] at h
    split at h
    · cases h
      refine ⟨[], s.core.threads t, ?_, hrep⟩
      have : setLane s.core.threads t (s.core.threads t) = s.core.threads := by
        funext u; unfold setLane; split
        · rename_i hu; rw [hu]
        · rfl
      rw [this, hmem]
      exact .nil
    · rename_i hgo
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Option.not_isSome_iff_eq_none] at hgo
      have hr : (s.core.threads t).running = true := hrep.running ▸ hgo.1
      have hc : classAt prog (s.core.threads t).dyn.label (s.core.threads t).pc ≠ .subgroup := by
        intro hc
        unfold classAt at hc
        split at hc
        · cases hc
        · cases hc
        · rename_i b i hs
          rw [(atGroup_eq hrep i).mpr ⟨b, hs, hc⟩] at hgo; cases hgo.2
        · cases hc
      have next : ∀ {l₁ : FastLane} {mem₁ : Mem} {ev : List Proto},
          l.exec (FastProg.of prog) mem = .ok (l₁, mem₁, ev) → ∀ {l₂ : FastLane},
          (∀ th₁, Rep l₁ th₁ → Rep l₂ (counted th₁ ev)) →
          laneLoop (FastProg.of prog) fuel l₂ mem₁ (k + 1) = .ok (l', mem', k') →
          ∃ tr th', Simt.Exec SSO env prog s tr { s with core := { s.core with
            threads := setLane s.core.threads t th', mem := mem' } } ∧ Rep l' th' := by
        intro l₁ mem₁ ev hx l₂ hl₂ hloop
        obtain ⟨th₁, h1, h2⟩ := exec_sound hrep hx
        rw [hmem] at h1
        obtain ⟨e, hs⟩ := lane_choice (env := env) hm hub hr hc h1
        obtain ⟨tr, th', h3, h4⟩ := laneLoop_sound hm (t := t) hloop (s := { s with core := { s.core with
            threads := setLane s.core.threads t (counted th₁ ev), mem := mem₁ } }) (by simpa [setLane] using hl₂ th₁ h2) rfl hub
        refine ⟨e ++ tr, th', (Exec.one _ hs).trans ?_, h4⟩
        have : ∀ (a b : Thread), setLane (setLane s.core.threads t a) t b = setLane s.core.threads t b := by
          intro a b; funext u; unfold setLane; split <;> rfl
        simpa only [this] using h3
      split at h
      · cases h
      · rename_i hx
        refine next hx (fun th₁ h => ?_) h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h7a, h7b, h7c, h8⟩ := h
        exact ⟨h1, h2, h3, h4, h5, h6, congrArg (· + _) h7, h7a, h7b, h7c, h8⟩

theorem runLane_sound (hm : env.memMode = .sc) {fuel : Nat} {t : Fin n} {fs fs' : FastState} {s : State n}
    (h : runLane (FastProg.of prog) fuel t.val fs = .ok fs') (hrep : RepCore fs s.core) :
    ∃ tr s', Simt.Exec SSO env prog s tr s' ∧ RepCore fs' s'.core := by
  unfold runLane at h
  have ht : t.val < fs.lanes.size := hrep.size ▸ t.isLt
  rw [dite_eq_left ht] at h
  simp only at h
  split at h
  · cases h
  · rename_i l' mem' k' hl
    cases h
    obtain ⟨l, h1, h2⟩ := hrep.lanes t
    have hlt : fs.lanes[t.val] = l := by
      rw [Array.getElem?_eq_getElem ht] at h1; exact Option.some.inj h1
    rw [hlt] at hl
    obtain ⟨tr, th', h3, h4⟩ := laneLoop_sound (env := env) hm (t := t) hl h2 hrep.mem hrep.ub
    refine ⟨tr, _, h3, by simp [hrep.size], fun u => ?_, rfl, hrep.ub⟩
    by_cases hu : u = t
    · subst hu
      refine ⟨l', ?_, by simpa [setLane] using h4⟩
      simp [ht]
    · obtain ⟨m, h5, h6⟩ := hrep.lanes u
      have hne : t.val ≠ u.val := fun e => hu (Fin.ext e.symm)
      refine ⟨m, ?_, by simpa [setLane, hu] using h6⟩
      simp [hne, h5]

theorem runLanesFast_sound (hm : env.memMode = .sc) {fuel : Nat} : ∀ {ts : List Nat} {fs fs' : FastState}
    {s : State n}, (∀ t ∈ ts, t < n) → runLanesFast (FastProg.of prog) fuel ts fs = .ok fs' →
    RepCore fs s.core → ∃ tr s', Simt.Exec SSO env prog s tr s' ∧ RepCore fs' s'.core
  | [], _, _, s, _, h, hrep => by cases h; exact ⟨[], s, .nil, hrep⟩
  | t :: ts, fs, fs', s, hts, h, hrep => by
    simp only [runLanesFast, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i fs₁ h1
      obtain ⟨tr, s₁, h2, h3⟩ := runLane_sound (env := env) hm (t := ⟨t, hts t (by simp)⟩) h1 hrep
      obtain ⟨tr', s₂, h4, h5⟩ := runLanesFast_sound hm (fun u hu => hts u (by simp [hu])) h h3
      exact ⟨_, s₂, h2.trans h4, h5⟩

theorem aligned_eq {fs : FastState} {c : Core n} (hrep : RepCore fs c) (d : Dyn) (pc : Nat)
    (h : alignedFast fs.lanes d pc = true) : c.aligned d pc = true := by
  simp only [Core.aligned, List.all_eq_true, List.mem_finRange, forall_const]
  intro u
  obtain ⟨l, h1, h2⟩ := hrep.lanes u
  unfold alignedFast at h
  rw [Array.all_eq_true_iff_forall_mem] at h
  have := h l (Array.mem_of_getElem? h1)
  simp only [Thread.mayReach, FastLane.view, h2.running, h2.dyn, h2.pc, h2.stack, h2.calls] at this
  exact this

theorem findSome_none {α β : Type} (f : α → Res β) (g : α → UbReason → RunError) (ls : List α)
    (h : (ls.findSome? fun u => (f u).ub?.map (g u)) = none) : (ls.findSome? fun u => (f u).ub?) = none := by
  rw [List.findSome?_eq_none_iff] at h ⊢
  intro u hu
  have := h u hu
  simpa using this

/-- The executor's subgroup instruction is the group step of the semantics. -/
theorem groupFast_sound {fs fs' : FastState} {s : State n} (hrep : RepCore fs s.core) {t : Fin n} {i : Instr}
    {b : Block Instr} (hr : (s.core.threads t).running = true)
    (hsite : siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = some (.instr b i))
    (hcls : i.cls = .subgroup) (hal : s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true)
    (h : groupFast fs (s.core.threads t).dyn (s.core.threads t).pc i = .ok fs') :
    ∃ tr s', Simt.Exec SSO env prog s tr s' ∧ RepCore fs' s'.core := by
  generalize hd : (s.core.threads t).dyn = d at *
  generalize hp : (s.core.threads t).pc = pc at *
  have hstep : step SSO env prog s (.group t) = some
      ({ s with core := (groupStep env i (s.core.atSite d pc) s.core).1 },
        (groupStep env i (s.core.atSite d pc) s.core).2) := by
    simp only [step, hd, hp]
    rw [ite_eq_left (by simp [hrep.ub, hr, hal]), hsite]
    simp [hcls]
  refine ⟨_, _, Exec.one _ hstep, ?_⟩
  obtain ⟨hsz, hl, hmem, hub⟩ := hrep
  subst hsz
  have hl' : ∀ u : Fin fs.lanes.size, Rep fs.lanes[u] (s.core.threads u) := by
    intro u
    obtain ⟨l, h1, h2⟩ := hl u
    rw [Array.getElem?_eq_getElem u.isLt] at h1
    exact Option.some.inj h1 ▸ h2
  have hact : (fun u : Fin fs.lanes.size => fs.lanes[u].running && fs.lanes[u].dyn == d && fs.lanes[u].pc == pc) =
      s.core.atSite d pc := by
    funext u; simp only [Core.atSite, (hl' u).running, (hl' u).dyn, (hl' u).pc]
  cases i <;> try cases hcls
  · rename_i r op args
    have hargs : ∀ u : Fin fs.lanes.size, (fs.lanes[u].view args).getAll args = (s.core.threads u).getAll args := by
      intro u
      have := getAll_frame (th := fs.lanes[u].view args) (R := (s.core.threads u).regs) ((hl' u).seen args)
      rw [← (hl' u).eq] at this
      exact this.symm
    unfold groupFast at h
    simp only [Array.getElem_ofFn, Fin.getElem_fin] at h
    simp only [Fin.getElem_fin] at hargs hact
    simp only [hargs, hact] at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        cases h
        have e1 := findSome_none _ _ _ h1
        have e2 := findSome_none _ _ _ h2
        have f1 : firstUb (fun u => (s.core.threads u).getAll args) (lanes (s.core.atSite d pc)) = none := e1
        have f2 : firstUb (groupEval op (s.core.atSite d pc) fun u => ((s.core.threads u).getAll args).getD [])
            (lanes (s.core.atSite d pc)) = none := e2
        simp only [groupStep, f1, f2]
        refine ⟨by simp, fun u => ?_, hmem, hub⟩
        rw [Array.getElem?_ofFn, dite_eq_left u.isLt]
        refine ⟨_, rfl, ?_⟩
        have hu := hl' u
        have ha := congrFun hact u
        simp only [Fin.eta, ha]
        split
        · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g7a, g7b, g7c, g8⟩ := hu
          exact ⟨g1, g2, by simp only [Thread.def_]; rw [← g3]; rfl, g4, g5, g6, g7, g7a, g7b, g7c,
            fun q => lookup_define _ _ g8 [(r, _)] q⟩
        · exact hu
  · rename_i x m sem
    unfold groupFast at h
    simp only at h
    split at h
    · cases h
    rename_i hall
    cases h
    have hno : ¬ ((env.needsAll x && s.core.missing (s.core.atSite d pc)) = true) := by
      intro hbad
      rw [Bool.and_eq_true] at hbad
      apply hall
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have := hbad.1; revert this; cases x <;> simp [Env.needsAll]
      · have h2 := hbad.2
        simp only [Core.missing, List.any_eq_true, List.mem_finRange, true_and] at h2
        obtain ⟨u, hu⟩ := h2
        rw [Array.any_eq_true]
        refine ⟨u.val, u.isLt, ?_⟩
        have ha := congrFun hact u
        simp only [Fin.getElem_fin] at ha
        rw [← ha, ← (hl' u).launched] at hu
        exact hu
    simp only [groupStep]
    rw [ite_eq_right hno]
    refine ⟨by simp, fun u => ?_, hmem, hub⟩
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem u.isLt, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    have ha := congrFun hact u
    simp only [Fin.getElem_fin] at ha
    rw [ha]
    have hu := hl' u
    split
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g7a, g7b, g7c, g8⟩ := hu
      exact ⟨g1, g2, by simp only; rw [← g3]; rfl, g4, g5, g6, by simp only; rw [← g7]; rfl, g7a, g7b, g7c, g8⟩
    · exact hu

theorem readyLane_sound {fs : FastState} {s : State n} (hrep : RepCore fs s.core) {l : FastLane} {i : Instr}
    (h : readyLane (FastProg.of prog) fs.lanes = some (l, i)) : ∃ (t : Fin n) (b : Block Instr),
      l.dyn = (s.core.threads t).dyn ∧ l.pc = (s.core.threads t).pc ∧ (s.core.threads t).running = true ∧
      siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = some (.instr b i) ∧ i.cls = .subgroup ∧
      s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true := by
  unfold readyLane at h
  obtain ⟨m, hm, h⟩ := Array.exists_of_findSome?_eq_some h
  obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
  have hk' : k < n := hrep.size ▸ hk
  obtain ⟨m, h1, h2⟩ := hrep.lanes ⟨k, hk'⟩
  rw [Array.getElem?_eq_getElem hk] at h1
  rw [Option.some.inj h1] at h
  split at h
  · cases h
  · rename_i hr
    split at h
    · rename_i j hj
      split at h
      · rename_i hal
        cases h
        obtain ⟨b, h3, h4⟩ := (atGroup_eq h2 _).mp hj
        refine ⟨⟨k, hk'⟩, b, h2.dyn, h2.pc, h2.running ▸ (by simpa using hr), h3, h4, ?_⟩
        rw [← h2.dyn, ← h2.pc]
        exact aligned_eq hrep _ _ hal
      · cases h
    · cases h

/-- Where a run of a subgroup ends. -/
def StopOk (prog : Prog) (fs : FastState) (s : State n) : Stop → Prop
  | .done => fs.lanes.all (!·.running) = true
  | .barrier d pc i => ∃ (t : Fin n) (b : Block Instr), d = (s.core.threads t).dyn ∧ pc = (s.core.threads t).pc ∧
      (s.core.threads t).running = true ∧
      siteAt prog (s.core.threads t).dyn.label (s.core.threads t).pc = some (.instr b i) ∧ i.cls = .subgroup ∧
      s.core.aligned (s.core.threads t).dyn (s.core.threads t).pc = true

theorem runSubgroup_sound (hm : env.memMode = .sc) {laneFuel : Nat} : ∀ {fuel : Nat} {fs fs' : FastState}
    {stop : Stop} {s : State n}, runSubgroup (FastProg.of prog) laneFuel fuel fs = .ok (fs', stop) →
    RepCore fs s.core → ∃ tr s', Simt.Exec SSO env prog s tr s' ∧ RepCore fs' s'.core ∧ StopOk prog fs' s' stop
  | 0, _, _, _, _, h, _ => by cases h
  | fuel + 1, fs, fs', stop, s, h, hrep => by
    simp only [runSubgroup, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i fs₁ h1
      obtain ⟨tr, s₁, h2, h3⟩ := runLanesFast_sound (env := env) hm (by
        intro t ht; rw [List.mem_range, hrep.size] at ht; exact ht) h1 hrep
      split at h
      · rename_i hd
        cases h
        exact ⟨tr, s₁, h2, h3, hd⟩
      · split at h
        · cases h
        · rename_i l i hready
          obtain ⟨t, b, e1, e2, e3, e4, e5, e6⟩ := readyLane_sound h3 hready
          split at h
          · cases h
            exact ⟨tr, s₁, h2, h3, t, b, e1, e2, e3, e4, e5, e6⟩
          · split at h
            · cases h
            · rename_i fs₂ h4
              rw [e1, e2] at h4
              obtain ⟨tr', s₂, h5, h6⟩ := groupFast_sound (env := env) h3 e3 e4 e5 e6 h4
              obtain ⟨tr'', s₃, h7, h8, h9⟩ := runSubgroup_sound hm h h6
              exact ⟨_, s₃, (h2.trans h5).trans h7, h8, h9⟩

/-- **The executor computes `SSO` executions.** If it finishes a workgroup made of one subgroup, then the
semantics has an execution from the same state, without undefined behaviour, in which every lane returns and
memory ends as the executor says. -/
theorem runGroup_sound (hm : env.memMode = .sc) {laneFuel : Nat} : ∀ {fuel : Nat} {fs : FastState} {mem mem' : Mem}
    {out : List FastState} {s : State n}, runGroup (FastProg.of prog) laneFuel fuel [fs] mem = .ok (out, mem') →
    RepCore { fs with mem } s.core →
    ∃ tr s', Simt.Exec SSO env prog s tr s' ∧ s'.core.done ∧ s'.core.ub = none ∧ s'.core.mem = mem'
  | 0, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, fs, mem, mem', out, s, h, hrep => by
    simp only [runGroup, runGroup.phase, bind, Except.bind, Except.mapError] at h
    cases h1 : runSubgroup (FastProg.of prog) laneFuel runGroup.fuelPerPhase { fs with mem } with
    | error e => rw [h1] at h; cases h
    | ok r =>
      obtain ⟨fs₁, stop⟩ := r
      rw [h1] at h
      obtain ⟨tr, s₁, h2, h3, h4⟩ := runSubgroup_sound (env := env) hm h1 hrep
      cases stop with
      | done =>
        cases h
        refine ⟨tr, s₁, h2, fun t => ?_, h3.ub, h3.mem.symm⟩
        obtain ⟨l, h5, h6⟩ := h3.lanes t
        have hall : fs₁.lanes.all (!·.running) = true := h4
        rw [Array.all_eq_true_iff_forall_mem] at hall
        have := hall l (Array.mem_of_getElem? h5)
        rw [← h6.running]; simpa using this
      | barrier d pc i =>
        obtain ⟨t, b, e1, e2, e3, e4, e5, e6⟩ := h4
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ite_false,
          List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, ne_eq, not_true_eq_false, or_self,
          bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases h
        · rename_i sgs hs
          split at hs
          · cases hs
          · rename_i fs₂ hg
            split at hg
            · cases hg
            · cases hs
              rw [e1, e2] at hg
              obtain ⟨tr', s₂, h5, h6⟩ := groupFast_sound (env := env) h3 e3 e4 e5 e6 hg
              have hmem : { fs₂ with mem := fs₁.mem } = fs₂ := by
                have : fs₂.mem = fs₁.mem := by
                  unfold groupFast at hg
                  split at hg
                  · simp only at hg
                    split at hg
                    · cases hg
                    · split at hg
                      · cases hg
                      · cases hg; rfl
                  · simp only at hg
                    split at hg
                    · cases hg
                    · cases hg; rfl
                  · cases hg
                rw [← this]
              obtain ⟨tr'', s₃, h7, h8, h9, h10⟩ := runGroup_sound hm h (by rw [hmem]; exact h6)
              exact ⟨_, s₃, (h2.trans h5).trans h7, h8, h9, h10⟩

end

/-- The executor starts where the semantics does. -/
theorem start_sound (k : LiftedKernel) (sh : Shape) (wg sg : Nat) (mem : Mem) :
    RepCore { lanes := k.startLanes sh (FastLane.define {} k.consts) wg sg, mem }
      (init k.prog (fun t : Fin sh.sgSize => k.active sh sg t) (fun t => k.regs sh wg sg t) mem).core := by
  refine ⟨by simp [LiftedKernel.startLanes], fun t => ?_, rfl, rfl⟩
  refine ⟨_, by simp only [LiftedKernel.startLanes]; rw [Array.getElem?_ofFn, dite_eq_left t.isLt], ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r => ?_⟩
  refine lookup_define _ k.consts (fun q => ?_) _ r
  have := lookup_define {} [] (by simp) k.consts q
  rwa [List.append_nil] at this

/-- **A run of a lifted kernel is an execution of the semantics.** -/
theorem run_sound (k : LiftedKernel) (sh : Shape) (wg : Nat) {laneFuel fuel : Nat} {mem mem₀ mem' : Mem}
    {out : List FastState}
    (h : runGroup (FastProg.of k.prog) laneFuel fuel
      [{ mem := mem₀, lanes := k.startLanes sh (FastLane.define {} k.consts) wg 0 }] mem = .ok (out, mem')) :
    ∃ tr s', Simt.Exec SSO {} k.prog
        (init k.prog (fun t : Fin sh.sgSize => k.active sh 0 t) (fun t => k.regs sh wg 0 t) mem) tr s' ∧
      s'.core.done ∧ s'.core.ub = none ∧ s'.core.mem = mem' :=
  runGroup_sound rfl h (start_sound k sh wg 0 mem)

#leanspv_verify_axioms run_sound
#leanspv_verify_axioms execInstr_frame
#leanspv_verify_axioms runGroup_sound

end LeanSpv.Lift
