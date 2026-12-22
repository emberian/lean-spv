import LeanSpv.Verify.Lanes

/-!
# Runs of a lane in segments (`LeanSpv.Verify.Segments`)

Evaluating a long lane at once compares terms in which every value is written out in its inputs. Here a run is cut into
segments. A segment starts from a thread whose register file names only the registers the segment reads, with
variables for their values, so one evaluation covers all lanes and all values.

`laneTrail_ext` justifies this: more registers do not change a run that is defined. `Reaches` is the outcome of a
segment, `Reaches.trans` puts two together, and `Reaches.of_eval` gets one from an evaluation.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-! ## More registers -/

/-- `r'` gives every register of `r` the same value. -/
def Ext (r r' : List (Id × Value)) : Prop := ∀ x v, r.lookup x = some v → r'.lookup x = some v

theorem Ext.refl (r : List (Id × Value)) : Ext r r := fun _ _ h => h
theorem Ext.trans {r s t : List (Id × Value)} (h : Ext r s) (h' : Ext s t) : Ext r t := fun x v hx => h' x v (h x v hx)

theorem Ext.cons {r r' : List (Id × Value)} (h : Ext r r') (x : Id) (v : Value) : Ext ((x, v) :: r) ((x, v) :: r') := by
  intro y w hy
  rw [List.lookup_cons] at hy ⊢
  split at hy
  · exact hy
  · exact h y w hy

theorem Ext.append {r r' : List (Id × Value)} (h : Ext r r') : ∀ l, Ext (l ++ r) (l ++ r')
  | [] => h
  | (x, v) :: l => (Ext.append h l).cons x v

/-- `x` is defined only if `y` is, with a related result. -/
def Le {α β : Type} (P : α → β → Prop) (x : Res α) (y : Res β) : Prop := ∀ a, x = .ok a → ∃ b, y = .ok b ∧ P a b

theorem Le.bind {α α' β β' : Type} {Q : α → α' → Prop} {P : β → β' → Prop} {x : Res α} {y : Res α'}
    {f : α → Res β} {g : α' → Res β'} (h : Le Q x y) (h' : ∀ a b, Q a b → Le P (f a) (g b)) :
    Le P (x >>= f) (y >>= g) := by
  intro c hc
  cases x with
  | ub r => cases hc
  | ok a =>
    obtain ⟨b, rfl, hq⟩ := h a rfl
    exact h' a b hq c hc

theorem Le.same {α β β' : Type} {P : β → β' → Prop} (x : Res α) {f : α → Res β} {g : α → Res β'}
    (h : ∀ a, Le P (f a) (g a)) : Le P (x >>= f) (x >>= g) :=
  .bind (Q := Eq) (fun a ha => ⟨a, ha, rfl⟩) fun a _ hab => hab ▸ h a

theorem Le.eq {α β β' : Type} {P : β → β' → Prop} {x y : Res α} {f : α → Res β} {g : α → Res β'} (hx : Le Eq x y)
    (h : ∀ a, Le P (f a) (g a)) : Le P (x >>= f) (y >>= g) := .bind hx fun a _ hab => hab ▸ h a

theorem Le.ok {α β : Type} {P : α → β → Prop} {a : α} {b : β} (h : P a b) : Le P (.ok a) (.ok b) := by
  intro c hc; cases hc; exact ⟨b, rfl, h⟩

theorem Le.ub {α β : Type} {P : α → β → Prop} {r : UbReason} {y : Res β} : Le P (.ub r) y := fun _ h => by cases h

/-- The thread with another register file. -/
def withRegs (th : Thread) (r : List (Id × Value)) : Thread := { th with regs := r }

/-- The same thread with more registers. -/
def More (th th' : Thread) : Prop := th' = withRegs th th'.regs ∧ Ext th.regs th'.regs

theorem More.mk' {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) : More th (withRegs th r) := ⟨rfl, h⟩

section
variable {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r)
include h

theorem get_le (x : Id) : Le Eq (th.get x) ((withRegs th r).get x) := by
  intro v hv
  unfold Thread.get at hv ⊢
  cases hl : th.regs.lookup x with
  | none => rw [hl] at hv; cases hv
  | some w =>
    rw [hl] at hv; cases hv
    exact ⟨_, by rw [show (withRegs th r).regs = r from rfl, h x _ hl]; rfl, rfl⟩

theorem getS_le (x : Id) : Le Eq (th.getS x) ((withRegs th r).getS x) :=
  .eq (get_le h x) fun _ => fun a ha => ⟨a, ha, rfl⟩

theorem getAll_le : ∀ xs, Le Eq (th.getAll xs) ((withRegs th r).getAll xs)
  | [] => .ok rfl
  | x :: xs => .eq (get_le h x) fun _ => .eq (getAll_le xs) fun _ => .ok rfl

theorem chain_le : ∀ (xs : List PtrIndex) (off : Nat), Le Eq (th.chain xs off) ((withRegs th r).chain xs off)
  | [], _ => .ok rfl
  | x :: xs, off => .eq (getS_le h _) fun _ => .same _ fun i => by
    split
    · exact chain_le xs _
    · exact .ub

theorem phis_le : ∀ ps, Le Eq (th.phis ps) ((withRegs th r).phis ps)
  | [] => .ok rfl
  | _ :: ps => .same _ fun _ => .eq (get_le h _) fun _ => .eq (phis_le ps) fun _ => .ok rfl

end

/-- Outcomes of a step from a thread and from one with more registers. -/
def Same (a b : Thread × Mem × List Proto) : Prop := More a.1 b.1 ∧ b.2 = a.2

theorem Same.def_ {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) (x : Id) (v : Value) (m : Mem) (e : List Proto) :
    Same (th.def_ x v, m, e) ((withRegs th r).def_ x v, m, e) := ⟨⟨rfl, h.cons x v⟩, rfl⟩

theorem loadAll_priv {mode : MemMode} {rv : Oracle} {th th' : Thread} (h : th'.priv = th.priv) (m : Mem) (p : Ptr)
    (acc : Access) : ∀ l : MemLayout, loadAll mode rv th' m p acc l = loadAll mode rv th m p acc l
  | [] => rfl
  | x :: l => by simp only [loadAll, loadCell, h, loadAll_priv h m p acc l]

theorem storeAll_priv (p : Ptr) (acc : Access) : ∀ (l : MemLayout) (xs : List Scalar) {th th' : Thread} (_ : th'.priv = th.priv)
    (m : Mem), storeAll p acc l xs th' m = storeAll p acc l xs th m
  | [], [], _, _, h, _ => by simp only [storeAll, h]
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | x :: l, s :: xs, th, th', h, m => by
    have : ∀ (a : Mem) n, storeAll p acc l xs { th' with priv := a } n = storeAll p acc l xs { th with priv := a } n :=
      fun a n => storeAll_priv p acc l xs (th := { th with priv := a }) (th' := { th' with priv := a }) rfl n
    simp only [storeAll, storeCell, h, this]

theorem execInstr_le {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) (mode : MemMode) (rv : Oracle) (m : Mem)
    (i : Instr) : Le Same (execInstr mode rv th m i) (execInstr mode rv (withRegs th r) m i) := by
  have put : ∀ (x : Id) (v : Value) (e : List Proto),
      Le Same (.ok (th.def_ x v, m, e)) (.ok ((withRegs th r).def_ x v, m, e)) := fun x v e => .ok (.def_ h x v m e)
  have g := fun x => get_le h x
  have s := fun x => getS_le h x
  cases i <;> simp only [execInstr]
  case «variable» =>
    split
    · exact .ok ⟨⟨rfl, h.cons _ _⟩, rfl⟩
    · exact .ub
  case bin => exact .eq (g _) fun _ => .eq (g _) fun _ => .same _ fun _ => put _ _ _
  case un => exact .eq (g _) fun _ => .same _ fun _ => put _ _ _
  case select => exact .eq (s _) fun _ => .same _ fun _ => .eq (g _) fun _ => put _ _ _
  case uMulExtended => exact .eq (s _) fun _ => .eq (s _) fun _ => .same _ fun _ => put _ _ _
  case compositeConstruct => exact .eq (getAll_le h _) fun _ => .same _ fun _ => put _ _ _
  case compositeExtract =>
    refine .eq (g _) fun v => ?_
    cases v with
    | scalar => exact .ub
    | comp => exact .same _ fun _ => put _ _ _
  case accessChain => exact .eq (s _) fun _ => .same _ fun _ => .eq (s _) fun _ => .same _ fun _ => put _ _ _
  case ptrChain => exact .eq (s _) fun _ => .same _ fun _ => .eq (chain_le h _ _) fun _ => put _ _ _
  case arrayLength => exact .eq (s _) fun _ => .same _ fun _ => .same _ fun _ => put _ _ _
  case bitFieldInsert =>
    exact .eq (s _) fun _ => .eq (s _) fun _ => .eq (s _) fun _ => .eq (s _) fun _ => .same _ fun _ => put _ _ _
  case bitFieldExtract => exact .eq (s _) fun _ => .eq (s _) fun _ => .eq (s _) fun _ => .same _ fun _ => put _ _ _
  case load =>
    refine .eq (s _) fun _ => .same _ fun p => ?_
    rw [show loadCell mode rv (withRegs th r) m p = loadCell mode rv th m p from rfl]
    exact .same _ fun _ => put _ _ _
  case store =>
    refine .eq (s _) fun _ => .same _ fun p => .eq (s _) fun _ => .same _ fun v => ?_
    rw [show storeCell (withRegs th r) m p v = storeCell th m p v from rfl]
    exact .same _ fun _ => .ok ⟨⟨rfl, h⟩, rfl⟩
  case atomicRmw =>
    refine .eq (s _) fun _ => .same _ fun p => .eq (s _) fun _ => .same _ fun v => ?_
    rw [show loadCell mode rv (withRegs th r) m p = loadCell mode rv th m p from rfl]
    exact .same _ fun _ => .same (storeCell th m p _) fun _ => .ok ⟨⟨rfl, h.cons _ _⟩, rfl⟩
  case atomicCompareExchange =>
    refine .eq (s _) fun _ => .same _ fun p => .eq (s _) fun _ => .same _ fun v => .eq (s _) fun _ => .same _ fun c => ?_
    rw [show loadCell mode rv (withRegs th r) m p = loadCell mode rv th m p from rfl]
    refine .same _ fun _ => ?_
    split
    · exact .same (storeCell th m p _) fun _ => .ok ⟨⟨rfl, h.cons _ _⟩, rfl⟩
    · exact put _ _ _
  case memoryBarrier => exact .ok ⟨⟨rfl, h⟩, rfl⟩
  case loadComposite =>
    refine .eq (s _) fun _ => .same _ fun p => ?_
    rw [loadAll_priv (th := th) (th' := withRegs th r) rfl]
    exact .same _ fun _ => put _ _ _
  case storeComposite =>
    refine .eq (s _) fun _ => .same _ fun p => .eq (g _) fun _ => .same _ fun xs => ?_
    rw [storeAll_priv _ _ _ _ (th := th) (th' := withRegs th r) rfl]
    exact .same _ fun _ => .ok ⟨⟨rfl, h⟩, rfl⟩
  case copyMemory =>
    refine .eq (s _) fun _ => .same _ fun q => .eq (s _) fun _ => .same _ fun p => ?_
    rw [loadAll_priv (th := th) (th' := withRegs th r) rfl]
    refine .same _ fun vs => ?_
    rw [storeAll_priv _ _ _ _ (th := th) (th' := withRegs th r) rfl]
    exact .same _ fun _ => .ok ⟨⟨rfl, h⟩, rfl⟩
  case copyObject => exact .eq (g _) fun _ => put _ _ _
  case bitcast => exact .eq (g _) fun _ => .same _ fun _ => put _ _ _
  case compositeInsert => exact .eq (g _) fun _ => .same _ fun _ => .eq (s _) fun _ => .same _ fun _ => put _ _ _
  case vectorShuffle => exact .eq (g _) fun _ => .same _ fun _ => .eq (g _) fun _ => .same _ fun _ => .same _ fun _ => put _ _ _
  case vectorExtractDynamic =>
    exact .eq (g _) fun _ => .same _ fun _ => .eq (s _) fun _ => .same _ fun _ => .same _ fun _ => put _ _ _
  case vectorInsertDynamic =>
    exact .eq (g _) fun _ => .same _ fun _ => .eq (s _) fun _ => .eq (s _) fun _ => .same _ fun _ => .same _ fun _ => put _ _ _
  case wide => exact .eq (g _) fun _ => .eq (g _) fun _ => .same _ fun _ => put _ _ _
  case convertUToPtr => exact .eq (s _) fun _ => .same _ fun _ => put _ _ _
  case convertPtrToU =>
    refine .eq (s _) fun _ => .same _ fun _ => ?_
    split
    · exact put _ _ _
    · exact .ub
  case call =>
    refine .bind (Q := More) ?_ fun _ _ hm => .ok ⟨hm, rfl⟩
    refine .eq (getAll_le h _) fun vs => ?_
    show Le More (ite (th.calls.any _ || _) _ _) (ite (th.calls.any _ || _) _ _)
    split
    · exact .ub
    · exact .ok ⟨rfl, h.append _⟩
  all_goals first | exact .ub | exact put _ _ _

theorem execTerm_le {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) (b : Block Instr) :
    Le More (execTerm th b) (execTerm (withRegs th r) b) := by
  have go : ∀ l, Le More (.ok (th.goto b l)) (.ok ((withRegs th r).goto b l)) := fun l => .ok ⟨rfl, h⟩
  have back : ∀ v, Le More (th.leave v) ((withRegs th r).leave v) := by
    intro v
    obtain ⟨_, _, _, _, _, _, _, _, _, calls, _⟩ := th
    unfold Thread.leave
    cases calls with
    | nil =>
      cases v with
      | none => exact .ok ⟨rfl, h⟩
      | some => exact .ub
    | cons c cs =>
      obtain ⟨_, _, _, _, _, ret, _⟩ := c
      cases ret <;> cases v <;> dsimp only [withRegs]
      · refine Le.ok (P := More) ?_; exact ⟨rfl, h⟩
      · refine Le.ok (P := More) ?_; exact ⟨rfl, h⟩
      · exact .ub
      · refine Le.ok (P := More) ?_; exact ⟨rfl, h.cons _ _⟩
  unfold execTerm
  split
  · exact go _
  · exact .eq (getS_le h _) fun _ => .same _ fun _ => go _
  · exact .eq (getS_le h _) fun _ => .same _ fun _ => go _
  · exact back _
  · exact .eq (get_le h _) fun _ => back _
  · exact .ub

theorem laneExec_le {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) (prog : Prog) (mode : MemMode) (rv : Oracle)
    (m : Mem) : Le Same (laneExec prog mode rv th m) (laneExec prog mode rv (withRegs th r) m) := by
  unfold laneExec
  show Le Same _ (match siteAt prog th.dyn.label th.pc with
    | some (.label b) => _ | some (.instr _ i) => _ | some (.term b) => _ | none => _)
  cases siteAt prog th.dyn.label th.pc with
  | none => exact .ub
  | some s =>
    cases s with
    | label b => exact .eq (phis_le h _) fun vs => .ok ⟨⟨rfl, h.append vs⟩, rfl⟩
    | instr b i => exact execInstr_le h mode rv m i
    | term b => exact .bind (execTerm_le h b) fun _ _ hm => .ok ⟨hm, rfl⟩

variable {prog : Prog} {M : Mem} {dec : Results}

theorem laneF_ext {rv : Oracle} {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) {u : Thread} {es : List LaneEvent}
    (hf : laneF prog M dec rv th = some (u, es)) :
    ∃ u', laneF prog M dec rv (withRegs th r) = some (u', es) ∧ More u u' := by
  unfold laneF at hf ⊢
  rw [show (withRegs th r).running = th.running from rfl, show (withRegs th r).dyn = th.dyn from rfl,
    show (withRegs th r).pc = th.pc from rfl]
  split at hf
  · cases hf
  · cases hf; exact ⟨_, rfl, ⟨rfl, h⟩⟩
  · split at hf
    · cases hf
    · rename_i hv
      cases hf
      obtain ⟨_, h1, -⟩ := getAll_le h _ _ hv
      simp only [h1]
      exact ⟨_, rfl, ⟨rfl, h.cons _ _⟩⟩
  · split at hf
    · cases hf
    · rename_i hx
      cases hf
      obtain ⟨⟨b1, b2, b3⟩, h1, ⟨h2, h3⟩, h4⟩ := laneExec_le h prog .free rv M _ hx
      simp only [h1]
      cases h4
      refine ⟨_, rfl, ?_, h3⟩
      simp only at h2
      rw [h2]; rfl

/-- **More registers do not change a run.** -/
theorem laneTrail_ext {o : Nat → Oracle} {th : Thread} {r : List (Id × Value)} (h : Ext th.regs r) : ∀ {K : Nat}
    {u : Thread} {es : List LaneEvent} {l : List ((Dyn × Nat) × Nat)}, laneTrail prog M dec o K th = some (u, es, l) →
    ∃ u', laneTrail prog M dec o K (withRegs th r) = some (u', es, l) ∧ More u u'
  | 0, u, es, l, hk => by cases hk; exact ⟨_, rfl, rfl, h⟩
  | K + 1, u, es, l, hk => by
    simp only [laneTrail] at hk ⊢
    split at hk
    · cases hk
    · rename_i th₁ es₁ l₁ h1
      obtain ⟨u₁, h2, h3⟩ := laneTrail_ext h h1
      split at hk
      · cases hk
      · rename_i th₂ es₂ h4
        cases hk
        obtain ⟨u₂, h5, h6⟩ := laneF_ext h3.2 h4
        rw [h2]
        rw [← h3.1] at h5
        have : here u₁ = here th₁ := by rw [h3.1]; rfl
        simp only [h5, this]
        exact ⟨_, rfl, h6⟩

/-! ## Segments one after another -/

/-- Meeting points of a segment that starts at step `k`. -/
def later (k : Nat) (l : List ((Dyn × Nat) × Nat)) : List ((Dyn × Nat) × Nat) := l.map fun x => (x.1, k + x.2)

theorem laneTrail_add {o : Nat → Oracle} {th u : Thread} {k : Nat} {es : List LaneEvent} {l : List ((Dyn × Nat) × Nat)}
    (h : laneTrail prog M dec o k th = some (u, es, l)) : ∀ {j : Nat} {v : Thread} {es' : List LaneEvent}
    {l' : List ((Dyn × Nat) × Nat)}, laneTrail prog M dec (fun i => o (k + i)) j u = some (v, es', l') →
    laneTrail prog M dec o (k + j) th = some (v, es ++ es', later k l' ++ l)
  | 0, v, es', l', hj => by cases hj; simpa [later] using h
  | j + 1, v, es', l', hj => by
    simp only [laneTrail] at hj
    split at hj
    · cases hj
    · rename_i th₁ es₁ l₁ h1
      split at hj
      · cases hj
      · rename_i th₂ es₂ h2
        cases hj
        rw [← Nat.add_assoc]
        simp only [laneTrail, laneTrail_add h h1, h2]
        split <;> simp [later]

/-- After `k` steps from `th` a lane has made the events `es`, met others at `l` (last first), and is at `c`: its state
is that of `c`, and its registers include those of `c`. -/
def Reaches (prog : Prog) (M : Mem) (dec : Results) (o : Nat → Oracle) (k : Nat) (th : Thread) (es : List LaneEvent)
    (l : List ((Dyn × Nat) × Nat)) (c : Thread) : Prop :=
  ∃ u, laneTrail prog M dec o k th = some (u, es, l) ∧ More c u

theorem Reaches.trans {o : Nat → Oracle} {k j : Nat} {th c d : Thread} {es es' : List LaneEvent}
    {l l' : List ((Dyn × Nat) × Nat)} (h : Reaches prog M dec o k th es l c)
    (h' : Reaches prog M dec (fun i => o (k + i)) j c es' l' d) :
    Reaches prog M dec o (k + j) th (es ++ es') (later k l' ++ l) d := by
  obtain ⟨u, h1, h2, h3⟩ := h
  obtain ⟨v, h4, h5⟩ := h'
  obtain ⟨w, h6, h7⟩ := laneTrail_ext h3 h4
  rw [← h2] at h6
  exact ⟨w, laneTrail_add h1 h6, by rw [h7.1, h5.1]; rfl, h5.2.trans h7.2⟩

/-- What an evaluation has to show: the state without registers, and the values of the registers of `c`. -/
def outcome (c : Thread) (r : Thread × List LaneEvent × List ((Dyn × Nat) × Nat)) :
    Thread × List (Option Value) × List LaneEvent × List ((Dyn × Nat) × Nat) :=
  (withRegs r.1 [], c.regs.map fun x => r.1.regs.lookup x.1, r.2)

theorem Reaches.of_eval {o : Nat → Oracle} {k : Nat} {th c : Thread} {es : List LaneEvent}
    {l : List ((Dyn × Nat) × Nat)} (h : (laneTrail prog M dec o k th).map (outcome c) =
      some (withRegs c [], c.regs.map (some ·.2), es, l)) : Reaches prog M dec o k th es l c := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨u, es', l'⟩, h1, h2⟩ := h
  simp only [outcome, Prod.mk.injEq] at h2
  obtain ⟨h2, h3, rfl, rfl⟩ := h2
  refine ⟨u, h1, ?_, fun x v hx => ?_⟩
  · have := congrArg (withRegs · u.regs) h2
    exact this
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.regs, p = (x, v) := by
      clear h1 h2 h3
      revert hx
      induction c.regs with
      | nil => intro hx; cases hx
      | cons q r ih =>
        intro hx
        rw [List.lookup_cons] at hx
        split at hx
        · rename_i he
          cases hx
          rw [beq_iff_eq] at he
          exact ⟨q, List.mem_cons_self .., by rw [he]⟩
        · obtain ⟨p, h1, h2⟩ := ih hx
          exact ⟨p, List.mem_cons_of_mem _ h1, h2⟩
    exact List.map_inj_left.mp h3 _ hp

/-- A segment that ends the run. -/
theorem Reaches.rows {o : Nat → Oracle} {k : Nat} {th c : Thread} {es : List LaneEvent} {l : List ((Dyn × Nat) × Nat)}
    (h : Reaches prog M dec o k th es l c) (hc : c.running = false) :
    laneRows prog M dec o k th = some (false, es, l.reverse) := by
  obtain ⟨u, h1, h2, -⟩ := h
  have : u.running = false := by rw [h2]; exact hc
  simp only [laneRows, h1, Option.map_some, this]

#leanspv_verify_axioms Reaches.trans
#leanspv_verify_axioms Reaches.of_eval
#leanspv_verify_axioms Reaches.rows

end LeanSpv.Verify
