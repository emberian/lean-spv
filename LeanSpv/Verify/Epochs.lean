import LeanSpv.Vulkan.LaneRun
import LeanSpv.Vulkan.Confluence

/-!
# Reasoning about dispatches lane by lane (`LeanSpv.Verify.Epochs`)

The events of an invocation, `events R a`, form a list. Its workgroup barriers divide it into epochs
(`epochOf`). An `Owner` names, for each word of shared memory and each epoch, the one invocation that may
write it; the others may access the word in that epoch only if it has no owner. `Owned` says that all
invocations respect this. It concerns the events of one invocation at a time, and it implies
`EpochDisjoint` (`Owned.disjoint`), so that the execution is free of data races.

The values follow from the lists alone: `read_shader` for a word another invocation left before a barrier,
`read_host` for the inputs, and `host_reads` for the outputs.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec LeanSpv.Vulkan

/-! ## Invocations and their events -/

/-- An invocation of a dispatch. -/
structure Inv (D : Dispatch) where
  w : Fin D.numWg
  g : Fin D.sgPerWg
  t : Fin D.sgSize
  deriving DecidableEq

variable {D : Dispatch} {R : D.Runs} {ex : Memory.Exec}

def Inv.tid (a : Inv D) : ThreadId := (D.env a.w a.g).tid a.t

theorem Inv.tid_inj {a b : Inv D} (h : a.tid = b.tid) : a = b := by
  obtain ⟨⟨w, _⟩, ⟨g, _⟩, ⟨t, _⟩⟩ := a
  obtain ⟨⟨w', _⟩, ⟨g', _⟩, ⟨t', _⟩⟩ := b
  simp only [Inv.tid, Env.tid, Dispatch.env, ThreadId.mk.injEq] at h
  obtain ⟨-, rfl, rfl, rfl⟩ := h
  rfl

/-- The events of invocation `a` in program order. -/
def events (R : D.Runs) (a : Inv D) : List LaneEvent := (ofThread (R.trace a.w a.g) a.tid).map erase

/-- Number of workgroup barriers before event `p`. -/
def epochOf (l : List LaneEvent) (p : Nat) : Nat := (l.take p).countP fun e => isWgBarrier e.kind

theorem epochOf_mono (l : List LaneEvent) {p q : Nat} (h : p ≤ q) : epochOf l p ≤ epochOf l q := by
  unfold epochOf
  exact List.Sublist.countP_le (List.take_sublist_take_left h)

/-- Location, width and value of the read an event makes. -/
def readOf : EventKind → Option (MemLoc × Nat × UInt64)
  | .read l w v _ | .rmw l w v _ => some (l, w, v)
  | _ => none

/-- Location, width and value of the write an event makes. -/
def writeOf : EventKind → Option (MemLoc × Nat × UInt64)
  | .write l w v _ | .rmw l w _ v => some (l, w, v)
  | _ => none

theorem isWg_erase (e : Emit) : isWgBarrier (erase e).kind = isWgBarrier e.kind := by
  obtain ⟨_, _, k, _, _, _⟩ := e
  cases k <;> try rfl
  rename_i d s; cases s <;> rfl

/-- Event `n` of the graph is event `p` of invocation `a`, which is `e`. -/
structure At (R : D.Runs) (ex : Memory.Exec) (n : Nat) (a : Inv D) (p : Nat) (e : LaneEvent) : Prop where
  shader : D.IsShader R n
  lt     : n < ex.size
  get    : (events R a)[p]? = some e
  thread : (ex.ev n).thread = a.tid
  po     : (ex.ev n).poIndex = p
  stage  : D.stage R n = epochOf (events R a) p + 1
  scope  : (ex.ev n).memScope = e.scope
  sem    : (ex.ev n).memSem = e.sem
  priv   : (ex.ev n).isPriv = e.isPriv
  read   : readOf (ex.ev n).kind = readOf e.kind
  write  : writeOf (ex.ev n).kind = writeOf e.kind
  kind   : eraseKind (ex.ev n).kind = e.kind
  /-- In the graph barriers have their numbers. -/
  number : isWgBarrier e.kind = true → (ex.ev n).kind = .controlBarrier (epochOf (events R a) p) .workgroup

theorem countP_before {l : List Emit} (h : l.map (·.poIndex) = List.range' 0 l.length) (p : Nat) (q : Emit → Bool) :
    l.countP (fun x => q x && decide (x.poIndex < p)) = (l.take p).countP q := by
  have get : ∀ {i : Nat} (hi : i < l.length), l[i].poIndex = i := by
    intro i hi
    have := congrArg (·[i]?) h
    simpa [hi] using this
  rw [← List.take_append_drop p l, List.countP_append, List.take_append_drop]
  have h1 : (l.take p).countP (fun x => q x && decide (x.poIndex < p)) = (l.take p).countP q := by
    apply List.countP_congr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hi
    rw [List.getElem_take, get (by omega)]
    simp [show i < p by omega]
  have h2 : (l.drop p).countP (fun x => q x && decide (x.poIndex < p)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, get (by omega)]
    simp
  rw [h1, h2, Nat.add_zero]

section
variable (h : Traced D R ex)
include h

theorem events_po (a : Inv D) :
    (ofThread (R.trace a.w a.g) a.tid).map (·.poIndex) = List.range' 0 (ofThread (R.trace a.w a.g) a.tid).length := by
  obtain ⟨s, hs⟩ := h.run a.w a.g
  have hp : _ = List.range' 0 _ := (trace_po hs a.t).2.1
  have hl := congrArg List.length hp
  simp only [List.length_map, List.length_range'] at hl
  exact hp.trans (by rw [← hl]; rfl)

omit h in
theorem at_mk {n : Nat} {a : Inv D} {e : Emit} (hn : D.IsShader R n) (he : ShaderEvent D R ex n a.w a.g e)
    (ht : e.thread = a.tid) {p : Nat} (hp : (ofThread (R.trace a.w a.g) a.tid)[p]? = some e) (hpo : e.poIndex = p)
    (hord : Dispatch.ordinal (R.trace a.w a.g) e = epochOf (events R a) p) : At R ex n a p (erase e) := by
  have hs := renumber_same (R.trace a.w a.g) e
  refine ⟨hn, he.lt, by simp only [events, List.getElem?_map, hp, Option.map_some], he.thread.trans ht, he.po.trans hpo,
    by rw [he.stage, hord], by rw [he.ev]; exact hs.2.2.1, by rw [he.ev]; exact hs.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he.ev]; simp only [asEvent, Dispatch.renumber]; split <;> rfl
  rotate_left 2
  rotate_left
  · intro hw
    rw [isWg_erase] at hw
    rw [he.ev]; simp only [asEvent, Dispatch.renumber, hw, ite_true, hord]
  all_goals
    rw [he.ev]
    simp only [asEvent, Dispatch.renumber, erase]
    split
    · rename_i hw
      unfold isWgBarrier at hw
      split at hw
      · rename_i hk; simp only [hk, eraseKind, readOf, writeOf]
      · cases hw
    · first
        | rfl
        | cases e.kind <;> rfl

theorem at_trace {a : Inv D} {e : Emit} (he : e ∈ R.trace a.w a.g) (ht : e.thread = a.tid) :
    ∃ p, (ofThread (R.trace a.w a.g) a.tid)[p]? = some e ∧ e.poIndex = p ∧
      Dispatch.ordinal (R.trace a.w a.g) e = epochOf (events R a) p := by
  have hm : e ∈ ofThread (R.trace a.w a.g) a.tid := by simp [ofThread, he, ht]
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hm
  have hpo := events_po h a
  have hq : e.poIndex = p := by
    have := congrArg (·[p]?) hpo
    simp only [List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some, List.getElem?_range' hp, hpe] at this
    simpa using this
  refine ⟨p, by rw [List.getElem?_eq_getElem hp, hpe], hq, ?_⟩
  unfold Dispatch.ordinal epochOf events
  rw [← List.map_take, List.countP_map, ← countP_before hpo, ofThread, List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp, isWg_erase, ht, hq]
  cases x.thread == a.tid <;> cases isWgBarrier x.kind <;> cases decide (x.poIndex < p) <;> simp

/-- Every shader event is an event of an invocation, … -/
theorem at_of_shader {n : Nat} (hn : D.IsShader R n) : ∃ a p e, At R ex n a p e := by
  obtain ⟨w, g, e, he⟩ := shaderEvent h.events hn
  obtain ⟨t, ht, -⟩ := h.lane he
  obtain ⟨p, h1, h2, h3⟩ := at_trace h (a := ⟨w, g, t⟩) he.mem ht
  exact ⟨⟨w, g, t⟩, p, _, at_mk hn he ht h1 h2 h3⟩

/-- … and all of these occur. -/
theorem at_exists {a : Inv D} {p : Nat} {e : LaneEvent} (hp : (events R a)[p]? = some e) : ∃ n, At R ex n a p e := by
  simp only [events, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨e', hp, rfl⟩ := hp
  have hm := List.mem_of_getElem? hp
  simp only [ofThread, List.mem_filter, beq_iff_eq] at hm
  obtain ⟨q, h1, h2, h3⟩ := at_trace h hm.1 hm.2
  have hq : q = p := by
    have hlt := (List.getElem?_eq_some_iff.mp hp).1
    have := congrArg (·[p]?) (events_po h a)
    simp only [List.getElem?_map, hp, Option.map_some, List.getElem?_range' hlt] at this
    rw [← h2]; simpa using this
  subst hq
  obtain ⟨n, hn, he⟩ := shaderEvent_of_mem h.events hm.1
  exact ⟨n, at_mk hn he hm.2 h1 h2 h3⟩

end

section
variable (h : Staged D R ex)
include h

theorem at_unique {n m : Nat} {a : Inv D} {p : Nat} {e e' : LaneEvent} (hn : At R ex n a p e) (hm : At R ex m a p e') :
    n = m := Classical.byContradiction fun hne => by
  rcases po_total h.consistent.wf (sthd_iff.2 ⟨hn.lt, hm.lt, hn.thread.trans hm.thread.symm⟩) hne with hp | hp
  · have := (po_iff.1 hp).2.2.2; rw [hn.po, hm.po] at this; omega
  · have := (po_iff.1 hp).2.2.2; rw [hn.po, hm.po] at this; omega

end

/-! ## Accesses -/

theorem read_facts {e : MemEvent} {l : MemLoc} {w : Nat} {v : UInt64} (h : readOf e.kind = some (l, w, v)) :
    e.isR = true ∧ e.loc = l ∧ e.width = w ∧ e.readVal = v := by
  unfold readOf at h
  split at h <;> cases h <;> rename_i hk <;> simp [MemEvent.isR, MemEvent.loc, MemEvent.width, MemEvent.readVal, hk]

theorem write_facts {e : MemEvent} {l : MemLoc} {w : Nat} {v : UInt64} (h : writeOf e.kind = some (l, w, v)) :
    e.isW = true ∧ e.loc = l ∧ e.width = w ∧ e.writtenVal = v := by
  unfold writeOf at h
  split at h <;> cases h <;> rename_i hk <;> simp [MemEvent.isW, MemEvent.loc, MemEvent.width, MemEvent.writtenVal, hk]

theorem write_some {e : MemEvent} (h : e.isW = true) : writeOf e.kind = some (e.loc, e.width, e.writtenVal) := by
  unfold MemEvent.isW at h
  split at h <;> try cases h
  all_goals rename_i hk; simp [writeOf, MemEvent.loc, MemEvent.width, MemEvent.writtenVal, hk]

theorem read_some {e : MemEvent} (h : e.isR = true) : readOf e.kind = some (e.loc, e.width, e.readVal) := by
  unfold MemEvent.isR at h
  split at h <;> try cases h
  all_goals rename_i hk; simp [readOf, MemEvent.loc, MemEvent.width, MemEvent.readVal, hk]

/-! ## Ownership -/

/-- The part of a dispatch in which an access has to be coordinated: `Workgroup` memory by workgroup and
epoch, the descriptors in the dispatch as a whole. -/
def zone (l : MemLoc) (w s : Nat) : Nat × Nat := if l.storageClass = .workgroup then (w, s) else (0, 0)

/-- The invocation that may write a word, in each zone. -/
structure Ownership (D : Dispatch) where
  /-- Width of the words of a storage class and binding, in bytes. -/
  grain : StorageClass → Nat → Nat
  owner : MemLoc → Nat × Nat → Option (Inv D)

/-- An access to a whole word. -/
def Ownership.Word (O : Ownership D) (l : MemLoc) (w : Nat) : Prop :=
  0 < w ∧ w = O.grain l.storageClass l.binding ∧ w ∣ l.byteAddr

/-- An access to a shared variable that a barrier can hand over. -/
def Handed (l : MemLoc) (e : LaneEvent) (flag : Bool) : Prop :=
  l.storageClass = .workgroup → e.isPriv = false ∧ e.scope = .workgroup ∧ flag = true

/-- Event `e` of invocation `a` in epoch `s` respects `O`. -/
structure Ownership.Ok (O : Ownership D) (a : Inv D) (s : Nat) (e : LaneEvent) : Prop where
  read  : ∀ l w v, readOf e.kind = some (l, w, v) → O.Word l w ∧ Handed l e e.sem.hasVis ∧
    (O.owner l (zone l a.w s) = none ∨ O.owner l (zone l a.w s) = some a)
  write : ∀ l w v, writeOf e.kind = some (l, w, v) → O.Word l w ∧ Handed l e e.sem.hasAv ∧
    O.owner l (zone l a.w s) = some a

instance (O : Ownership D) (l : MemLoc) (w : Nat) : Decidable (O.Word l w) := by
  unfold Ownership.Word; infer_instance

instance (l : MemLoc) (e : LaneEvent) (flag : Bool) : Decidable (Handed l e flag) := by
  unfold Handed; infer_instance

/-- `Ownership.Ok` as a check that does not look at values. -/
def Ownership.allows (O : Ownership D) (a : Inv D) (s : Nat) (e : LaneEvent) : Bool :=
  let rd (l : MemLoc) (w : Nat) := decide (O.Word l w) && decide (Handed l e e.sem.hasVis) &&
    match O.owner l (zone l a.w s) with | none => true | some b => decide (b = a)
  let wr (l : MemLoc) (w : Nat) := decide (O.Word l w) && decide (Handed l e e.sem.hasAv) &&
    match O.owner l (zone l a.w s) with | none => false | some b => decide (b = a)
  match e.kind with
  | .read l w _ _ => rd l w
  | .write l w _ _ => wr l w
  | .rmw l w _ _ => rd l w && wr l w
  | _ => true

theorem Ownership.ok_of_allows {O : Ownership D} {a : Inv D} {s : Nat} {e : LaneEvent} (h : O.allows a s e = true) :
    O.Ok a s e := by
  have rd : ∀ {l : MemLoc} {w : Nat}, (decide (O.Word l w) && decide (Handed l e e.sem.hasVis) &&
      match O.owner l (zone l a.w s) with | none => true | some b => decide (b = a)) = true →
      O.Word l w ∧ Handed l e e.sem.hasVis ∧ (O.owner l (zone l a.w s) = none ∨ O.owner l (zone l a.w s) = some a) := by
    intro l w h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    have := h.2
    split at this
    · exact .inl (by assumption)
    · rename_i b hb; rw [decide_eq_true_eq] at this; subst this; exact .inr hb
  have wr : ∀ {l : MemLoc} {w : Nat}, (decide (O.Word l w) && decide (Handed l e e.sem.hasAv) &&
      match O.owner l (zone l a.w s) with | none => false | some b => decide (b = a)) = true →
      O.Word l w ∧ Handed l e e.sem.hasAv ∧ O.owner l (zone l a.w s) = some a := by
    intro l w h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    have := h.2
    split at this
    · cases this
    · rename_i b hb; rw [decide_eq_true_eq] at this; subst this; exact hb
  unfold Ownership.allows at h
  constructor <;> intro l w v he <;> split at h <;> rename_i hk <;> simp only [hk, readOf, writeOf] at he <;> cases he
  · exact rd h
  · exact rd (Bool.and_eq_true _ _ ▸ h).1
  · exact wr h
  · exact wr (Bool.and_eq_true _ _ ▸ h).2

/-- The check for all events of a list. -/
def Ownership.allowsAll (O : Ownership D) (a : Inv D) (l : List LaneEvent) : Bool :=
  go l 0
where
  go : List LaneEvent → Nat → Bool
  | [], _ => true
  | e :: l, s => O.allows a s e && go l (if isWgBarrier e.kind then s + 1 else s)

theorem Ownership.ok_of_allowsAll {O : Ownership D} {a : Inv D} {l : List LaneEvent} (h : O.allowsAll a l = true) :
    ∀ p e, l[p]? = some e → O.Ok a (epochOf l p) e := by
  have key : ∀ (l : List LaneEvent) (s : Nat), Ownership.allowsAll.go O a l s = true →
      ∀ p e, l[p]? = some e → O.Ok a (s + epochOf l p) e := by
    intro l
    induction l with
    | nil => intro s _ p e he; simp at he
    | cons f l ih =>
      intro s h p e he
      simp only [Ownership.allowsAll.go, Bool.and_eq_true] at h
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact Ownership.ok_of_allows h.1
      | succ p =>
        have := ih _ h.2 p e (by simpa using he)
        have hs : s + epochOf (f :: l) (p + 1) = (if isWgBarrier f.kind then s + 1 else s) + epochOf l p := by
          simp only [epochOf, List.take_succ_cons, List.countP_cons]
          split <;> omega
        rw [hs]; exact this
  intro p e he
  have := key l 0 h p e he
  rwa [Nat.zero_add] at this

def Owned (O : Ownership D) (R : D.Runs) : Prop :=
  ∀ a p e, (events R a)[p]? = some e → O.Ok a (epochOf (events R a) p) e

/-- Every workgroup barrier is `OpControlBarrier(Workgroup, Workgroup, AcquireRelease | WorkgroupMemory)`,
perhaps with more semantics. -/
def fullBarriers (prog : Prog) : Bool :=
  allInstrs prog Instr.fullBarrier && allInstrs prog (Instr.barrierHas SemClass.workgroup.flag)

/-- Words that overlap are the same. -/
theorem Ownership.Word.eq {O : Ownership D} {l l' : MemLoc} {w w' a : Nat} (h : O.Word l w) (h' : O.Word l' w')
    (hs : l.storageClass = l'.storageClass) (hb : l.binding = l'.binding) (h1 : l.byteAddr ≤ a)
    (h2 : a < l.byteAddr + w) (h3 : l'.byteAddr ≤ a) (h4 : a < l'.byteAddr + w') : l = l' ∧ w = w' := by
  obtain ⟨hw, h5, ⟨i, hi⟩⟩ := h
  obtain ⟨-, h6, ⟨j, hj⟩⟩ := h'
  rw [hs, hb, ← h6] at h5
  subst h5
  have e1 : a / w = i := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
  have e2 : a / w = j := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
  obtain ⟨s, b, x⟩ := l
  obtain ⟨s', b', x'⟩ := l'
  simp only at hs hb hi hj
  subst hs hb hi hj
  rw [← e1, ← e2]
  exact ⟨rfl, rfl⟩

theorem same_word {O : Ownership D} (hl : ex.layout = .distinct) {n m : Nat} (hs : ex.sloc n m)
    (h1 : O.Word (ex.ev n).loc (ex.ev n).width) (h2 : O.Word (ex.ev m).loc (ex.ev m).width) :
    (ex.ev n).loc = (ex.ev m).loc ∧ (ex.ev n).width = (ex.ev m).width := by
  obtain ⟨hsc, hb, a, t1, t2⟩ := sloc_distinct hl hs
  exact h1.eq h2 hsc hb t1.1 t1.2 t2.1 t2.2

/-- The word an access of the shader touches. -/
theorem Owned.word {O : Ownership D} (ho : Owned O R) {n : Nat} {a : Inv D} {p : Nat} {e : LaneEvent}
    (E : At R ex n a p e) (hrw : ex.RW n) : O.Word (ex.ev n).loc (ex.ev n).width := by
  have ok := ho a p e E.get
  have := hrw.2
  simp only [MemEvent.isAccess, Bool.or_eq_true] at this
  rcases this with hr | hw
  · exact (ok.read _ _ _ (E.read ▸ read_some hr)).1
  · exact (ok.write _ _ _ (E.write ▸ write_some hw)).1

/-- **Ownership implies that conflicting accesses are in different epochs.** -/
theorem Owned.disjoint {O : Ownership D} (h : Staged D R ex) (hb : fullBarriers D.prog = true) (ho : Owned O R) :
    EpochDisjoint D R ex := by
  intro n m hn hm hs hc ht
  obtain ⟨a, p, e, E⟩ := at_of_shader h.toTraced hn
  obtain ⟨b, q, f, F⟩ := at_of_shader h.toTraced hm
  have hrw := sloc_rw hs
  have hab : a ≠ b := fun e => ht (by rw [E.thread, F.thread, e])
  have hl := (same_word h.layout hs (ho.word E hrw.1) (ho.word F hrw.2)).1
  simp only [fullBarriers, Bool.and_eq_true] at hb
  have okE := ho a p e E.get
  have okF := ho b q f F.get
  -- the zones of the two accesses differ
  have hz : zone (ex.ev n).loc a.w (epochOf (events R a) p) ≠ zone (ex.ev n).loc b.w (epochOf (events R b) q) := by
    intro hz
    have own : ∀ {n : Nat} {a : Inv D} {p : Nat} {e : LaneEvent}, At R ex n a p e → O.Ok a (epochOf (events R a) p) e →
        (ex.W n → O.owner (ex.ev n).loc (zone (ex.ev n).loc a.w (epochOf (events R a) p)) = some a) ∧
        (ex.RW n → O.owner (ex.ev n).loc (zone (ex.ev n).loc a.w (epochOf (events R a) p)) = none ∨
          O.owner (ex.ev n).loc (zone (ex.ev n).loc a.w (epochOf (events R a) p)) = some a) := by
      intro n a p e E ok
      have hW : ex.W n → _ := fun hW => (ok.write _ _ _ (E.write ▸ write_some hW.2)).2.2
      refine ⟨hW, fun hrw => ?_⟩
      have := hrw.2
      simp only [MemEvent.isAccess, Bool.or_eq_true] at this
      rcases this with hr | hw
      · exact (ok.read _ _ _ (E.read ▸ read_some hr)).2.2
      · exact .inr (hW ⟨E.lt, hw⟩)
    have oE := own E okE
    have oF := own F okF
    rw [← hl, ← hz] at oF
    rcases hc with hc | hc
    · have h1 := oE.1 hc
      rcases oF.2 hrw.2 with h2 | h2
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; exact hab (Option.some.inj h2)
    · have h1 := oF.1 hc
      rcases oE.2 hrw.1 with h2 | h2
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; exact hab (Option.some.inj h2).symm
  have hwg : (ex.ev n).loc.storageClass = .workgroup := Classical.byContradiction fun hx => hz (by simp [zone, hx])
  -- `Workgroup` memory is common to one workgroup only
  have hww : a.w = b.w := by
    obtain ⟨c, t1, t2⟩ := sloc_iff.1 hs
    have e1 := t1.2
    have e2 := t2.2
    rw [h.layout] at e1 e2
    simp only [MemEvent.touches, MemEvent.base, Layout.distinct, Bool.and_eq_true, beq_iff_eq] at e1 e2
    have := e1.1.1.1.2.symm.trans e2.1.1.1.2
    rw [← hl, E.thread, F.thread, hwg] at this
    simp only [Home.of, StorageClass.isInvocationPrivate, Bool.false_eq_true, ite_false, ite_true, Inv.tid, Env.tid,
      Dispatch.env, Home.workgroup.injEq, true_and] at this
    exact Fin.ext this
  have hne : epochOf (events R a) p ≠ epochOf (events R b) q := fun he => hz (by rw [he, hww])
  have hand : e.isPriv = false ∧ e.scope = .workgroup := by
    have := hrw.1.2
    simp only [MemEvent.isAccess, Bool.or_eq_true] at this
    rcases this with hr | hw
    · have := (okE.read _ _ _ (E.read ▸ read_some hr)).2.1 hwg; exact ⟨this.1, this.2.1⟩
    · have := (okE.write _ _ _ (E.write ▸ write_some hw)).2.1 hwg; exact ⟨this.1, this.2.1⟩
  have hsc : ex.SCOPEge_WG n := .inr ⟨E.lt, by simp [E.scope, hand.2]⟩
  refine ⟨⟨⟨E.lt, ?_⟩, ⟨.workgroup, ⟨E.lt, ?_⟩, hb.2⟩, fun hW => .inl ⟨.inl ⟨E.lt, ?_⟩, hsc⟩,
    fun hR => .inl ⟨.inl ⟨E.lt, ?_⟩, hsc⟩⟩, ?_, ?_⟩
  · simp [MemEvent.isNONPRIV, hrw.1.2, E.priv, hand.1, hwg, StorageClass.isInvocationPrivate]
  · simp [hrw.1.2, MemEvent.semClass?, hwg, SemClass.ofStorage?]
  · have := (okE.write _ _ _ (E.write ▸ write_some hW.2)).2.1 hwg
    simp [MemEvent.isAV, hW.2, E.sem, this.2.2]
  · have := (okE.read _ _ _ (E.read ▸ read_some hR.2)).2.1 hwg
    simp [MemEvent.isVIS, hR.2, E.sem, this.2.2]
  · rw [swg_iff, E.thread, F.thread]
    refine ⟨E.lt, F.lt, ?_⟩
    simp only [Inv.tid, Env.tid, Dispatch.env, hww]
    exact ⟨rfl, rfl⟩
  · rw [E.stage, F.stage]; omega

/-! ## Values -/

theorem footprint (hl : ex.layout = .distinct) {n m : Nat} {l : MemLoc} {w : Nat} {u v : UInt64} (hw : 0 < w)
    (h1 : writeOf (ex.ev n).kind = some (l, w, u)) (h2 : readOf (ex.ev m).kind = some (l, w, v))
    (hh : Home.of l.storageClass (ex.ev n).thread = Home.of l.storageClass (ex.ev m).thread) :
    (ex.ev n).sameFootprint ex.layout (ex.ev m) = true := by
  have f1 := write_facts h1
  have f2 := read_facts h2
  have a1 := isAccess_of_isW f1.1
  have a2 := isAccess_of_isR f2.1
  rw [hl]
  simp [MemEvent.sameFootprint, MemEvent.overlaps, MemEvent.base, Layout.distinct, f1.2.1, f1.2.2.1, f2.2.1, f2.2.2.1,
    a1, a2, hh, Nat.blt]
  omega

theorem home_descriptor {l : MemLoc} (hl : Dispatch.hostVisible l.storageClass = true) (a b : ThreadId) :
    Home.of l.storageClass a = Home.of l.storageClass b := by
  simp only [Dispatch.hostVisible, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hl
  simp [Home.of, hl.1, hl.2]

/-- **A word left before a barrier.** Event `q` of `b` writes the word that event `p` of `a` reads in a later
epoch of the same workgroup, and any other write to it comes before `q` or after `p`. Then `a` reads what `b` wrote. -/
theorem read_shader {O : Ownership D} {pol : SimtStepPolicy} (he : VulkanDispatchExec pol D R ex)
    (hb : fullBarriers D.prog = true) (ho : Owned O R) {a b : Inv D} {p q : Nat} {e f : LaneEvent} {l : MemLoc}
    {w : Nat} {u v : UInt64} (hp : (events R a)[p]? = some e) (hq : (events R b)[q]? = some f)
    (hr : readOf e.kind = some (l, w, v)) (hw : writeOf f.kind = some (l, w, u))
    (hh : Home.of l.storageClass a.tid = Home.of l.storageClass b.tid)
    (hlt : epochOf (events R b) q < epochOf (events R a) p)
    (last : ∀ c r g w' u', (events R c)[r]? = some g → writeOf g.kind = some (l, w', u') →
      Home.of l.storageClass c.tid = Home.of l.storageClass b.tid →
      (c = b ∧ r ≤ q) ∨ epochOf (events R c) r < epochOf (events R b) q ∨
        epochOf (events R a) p < epochOf (events R c) r ∨ (c = a ∧ p < r)) : v = u := by
  have h := he.staged
  obtain ⟨n, E⟩ := at_exists h.toTraced hp
  obtain ⟨m, F⟩ := at_exists h.toTraced hq
  have kr : readOf (ex.ev n).kind = _ := E.read.trans hr
  have kw : writeOf (ex.ev m).kind = _ := F.write.trans hw
  have hW : ex.W m := ⟨F.lt, (write_facts kw).1⟩
  have hR : ex.R n := ⟨E.lt, (read_facts kr).1⟩
  have hd := ho.disjoint h hb
  have hb' := hb
  simp only [fullBarriers, Bool.and_eq_true] at hb'
  -- another write to the word
  have other : ∀ m', ex.W m' → ex.sloc m' m → D.stage R m' ≠ 0 → ∃ c r g, At R ex m' c r g ∧
      ((c = b ∧ r ≤ q) ∨ epochOf (events R c) r < epochOf (events R b) q ∨
        epochOf (events R a) p < epochOf (events R c) r ∨ (c = a ∧ p < r)) := by
    intro m' hW' hs hst
    have hsh : D.IsShader R m' := by
      rcases event_cases h.events hW'.1 with hx | hx | ⟨x, hx, rfl⟩
      · exact absurd (Staged.stage_pre hx) hst
      · exact hx
      · exfalso
        have hk := (hostPost h.events hx).kind
        have hmem := List.getElem_mem (l := [.deviceAvail, .deviceVis] ++
          D.cells.map fun (l, w, _) => EventKind.read l w (R.out l) false) (n := x) (by simpa [post_length] using hx)
        rw [← hk] at hmem
        have hw : (ex.ev _).isW = true := hW'.2
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
        rcases hmem with (hq | hq) | ⟨⟨l, w, c⟩, -, hq⟩
        · simp [MemEvent.isW, hq] at hw
        · simp [MemEvent.isW, hq] at hw
        · simp [MemEvent.isW, ← hq] at hw
    obtain ⟨c, r, g, G⟩ := at_of_shader h.toTraced hsh
    refine ⟨c, r, g, G, ?_⟩
    have hrw := sloc_rw hs
    have hsw := same_word h.layout hs (ho.word G hrw.1) (ho.word F hrw.2)
    have kg := G.write ▸ write_some hW'.2
    rw [hsw.1, (write_facts kw).2.1] at kg
    refine last c r g _ _ G.get kg ?_
    obtain ⟨x, t1, t2⟩ := sloc_iff.1 hs
    have e1 := t1.2
    have e2 := t2.2
    rw [h.layout] at e1 e2
    simp only [MemEvent.touches, MemEvent.base, Layout.distinct, Bool.and_eq_true, beq_iff_eq] at e1 e2
    have := e1.1.1.1.2.symm.trans e2.1.1.1.2
    rw [hsw.1, (write_facts kw).2.1, G.thread, F.thread] at this
    exact this
  have hval := (epoch_disjoint_dispatch_raceFree_and_deterministic he hb'.1 hd).2.2 m n hW hR
    (footprint h.layout ((ho b q f hq).write _ _ _ hw).1.1 kw kr (by rw [F.thread, E.thread]; exact hh.symm))
    (by rw [F.stage, E.stage]; omega)
    (fun m' hW' hs hst hne => ?_) (fun m' hW' hs hst => ?_)
  · rw [(read_facts kr).2.2.2, (write_facts kw).2.2.2] at hval; exact hval
  · obtain ⟨c, r, g, G, hx⟩ := other m' hW' hs (by rw [hst, F.stage]; omega)
    rw [G.stage, F.stage] at hst
    rcases hx with ⟨rfl, hx⟩ | hx | hx | ⟨rfl, hx⟩
    · have hne' : r ≠ q := by rintro rfl; exact hne (at_unique h G F)
      exact po_iff.2 ⟨G.lt, F.lt, G.thread.trans F.thread.symm, by rw [G.po, F.po]; omega⟩
    · omega
    · omega
    · have := epochOf_mono (events R c) (Nat.le_of_lt hx); omega
  · obtain ⟨c, r, g, G, hx⟩ := other m' hW' hs (by rw [F.stage] at hst; omega)
    rw [G.stage, F.stage] at hst
    rw [G.stage, E.stage]
    rcases hx with ⟨rfl, hx⟩ | hx | hx | ⟨rfl, hx⟩
    · have := epochOf_mono (events R c) hx; omega
    · omega
    · exact .inl (by omega)
    · exact .inr (po_iff.2 ⟨E.lt, G.lt, E.thread.trans G.thread.symm, by rw [E.po, G.po]; exact hx⟩)

/-! ### The host's words -/

/-- No two buffers of the dispatch have the same storage class and binding. -/
def Distinct (D : Dispatch) : Prop := (D.mem.map fun b => (b.sc, b.binding)).Nodup

instance : Decidable (Distinct D) := by unfold Distinct; infer_instance

/-- Two host accesses to different bytes. -/
def Apart (x y : MemLoc × Nat × Option UInt64) : Prop := ¬ (x.1.storageClass = y.1.storageClass ∧
  x.1.binding = y.1.binding ∧ ∃ a, (x.1.byteAddr ≤ a ∧ a < x.1.byteAddr + x.2.1) ∧ y.1.byteAddr ≤ a ∧ a < y.1.byteAddr + y.2.1)

theorem cells_apart (hd : Distinct D) : D.cells.Pairwise Apart := by
  unfold Dispatch.cells
  rw [List.pairwise_flatMap]
  constructor
  · intro b _
    rw [List.pairwise_map, elements, List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    rintro ⟨-, -, a, ⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    have := Nat.mul_le_mul_right (D.hostTy b.binding).bytes (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at this
    omega
  · have h1 : D.mem.Pairwise fun b b' => (b.sc, b.binding) ≠ (b'.sc, b'.binding) := List.pairwise_map.mp hd
    refine (h1.filter _).imp fun {b b'} hne => ?_
    intro x hx y hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
    intro hxy
    exact hne (Prod.ext hxy.1 hxy.2.1)

/-- The descriptors are divided into the words the host uses. -/
def Ownership.HostGrain (O : Ownership D) : Prop :=
  ∀ sc b, Dispatch.hostVisible sc = true → O.grain sc b = (D.hostTy b).bytes

theorem cells_word {O : Ownership D} (hg : O.HostGrain) {l : MemLoc} {w : Nat} {c : Option UInt64}
    (h : (l, w, c) ∈ D.cells) : O.Word l w ∧ Dispatch.hostVisible l.storageClass = true := by
  simp only [Dispatch.cells, List.mem_flatMap, List.mem_filter, List.mem_map, elements] at h
  obtain ⟨b, ⟨-, hv⟩, ⟨o, c'⟩, ⟨i, -, hi⟩, he⟩ := h
  cases hi; cases he
  exact ⟨⟨ElemTy.bytes_pos _, (hg _ _ hv).symm, Nat.dvd_mul_left _ _⟩, hv⟩

/-- The host's writes: one for every cell that has a value. -/
theorem host_write (h : Traced D R ex) {n : Nat} (hn : n < D.pre.length) (hW : ex.W n) :
    ∃ l w u, (l, w, some u) ∈ D.cells ∧ writeOf (ex.ev n).kind = some (l, w, u) ∧ D.hostWrites[n]? = some (.write l w u false) := by
  have hk := (hostPre h.events (R := R) hn).kind
  have hget : some (ex.ev n).kind = (D.hostWrites ++ [.deviceAvail, .deviceVis])[n]? := by
    rw [hk]; exact (List.getElem?_eq_getElem _).symm
  have hw : (ex.ev n).isW = true := hW.2
  rcases Nat.lt_or_ge n D.hostWrites.length with hx | hx
  · rw [List.getElem?_append_left hx] at hget
    have hm := List.mem_of_getElem? hget.symm
    simp only [Dispatch.hostWrites, List.mem_filterMap] at hm
    obtain ⟨⟨l, w, c⟩, hc, he⟩ := hm
    cases c with
    | none => cases he
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨l, w, u, hc, by rw [← he]; rfl, by rw [← hget, he]⟩
  · rw [List.getElem?_append_right hx] at hget
    have hm := List.mem_of_getElem? hget.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> simp [MemEvent.isW, hm] at hw

theorem hostWrites_apart (hd : Distinct D) {n m : Nat} {l l' : MemLoc} {w w' : Nat} {u u' : UInt64}
    (hn : D.hostWrites[n]? = some (.write l w u false)) (hm : D.hostWrites[m]? = some (.write l' w' u' false))
    (hne : n ≠ m) : Apart (l, w, none) (l', w', none) := by
  have h : D.hostWrites.Pairwise fun k k' => ∀ l w u l' w' u', k = .write l w u false → k' = .write l' w' u' false →
      Apart (l, w, none) (l', w', none) := by
    unfold Dispatch.hostWrites
    refine (cells_apart hd).filterMap _ fun x y hxy k hk k' hk' l w u l' w' u' e e' => ?_
    obtain ⟨lx, wx, cx⟩ := x
    obtain ⟨ly, wy, cy⟩ := y
    simp only [Option.map_eq_some_iff] at hk hk'
    obtain ⟨_, -, hk⟩ := hk
    obtain ⟨_, -, hk'⟩ := hk'
    rw [e] at hk; rw [e'] at hk'
    cases hk; cases hk'
    exact hxy
  rcases Nat.lt_or_gt_of_ne hne with hx | hx
  · obtain ⟨g1, e1⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨g2, e2⟩ := List.getElem?_eq_some_iff.mp hm
    exact List.pairwise_iff_getElem.mp h n m g1 g2 hx _ _ _ _ _ _ e1 e2
  · obtain ⟨g1, e1⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨g2, e2⟩ := List.getElem?_eq_some_iff.mp hm
    have := List.pairwise_iff_getElem.mp h m n g2 g1 hx _ _ _ _ _ _ e2 e1
    rintro ⟨h1, h2, a, h3, h4⟩
    exact this ⟨h1.symm, h2.symm, a, h4, h3⟩

/-- A write in the graph is one of the host's or of the shader's. -/
theorem write_shader (h : Traced D R ex) {n : Nat} (hW : ex.W n) (hn : ¬ n < D.pre.length) : D.IsShader R n := by
  rcases event_cases h.events hW.1 with hx | hx | ⟨x, hx, rfl⟩
  · exact absurd hx hn
  · exact hx
  · exfalso
    have hk := (hostPost h.events hx).kind
    have hmem := List.getElem_mem (l := [.deviceAvail, .deviceVis] ++
      D.cells.map fun (l, w, _) => EventKind.read l w (R.out l) false) (n := x) (by simpa [post_length] using hx)
    rw [← hk] at hmem
    have hw : (ex.ev _).isW = true := hW.2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
    rcases hmem with (hq | hq) | ⟨⟨l, w, c⟩, -, hq⟩
    · simp [MemEvent.isW, hq] at hw
    · simp [MemEvent.isW, hq] at hw
    · simp [MemEvent.isW, ← hq] at hw

/-- The host's write of a cell. -/
theorem host_cell (h : Traced D R ex) {l : MemLoc} {w : Nat} {u : UInt64} (hc : (l, w, some u) ∈ D.cells) :
    ∃ n, n < D.pre.length ∧ ex.W n ∧ writeOf (ex.ev n).kind = some (l, w, u) := by
  have hm : EventKind.write l w u false ∈ D.hostWrites := by
    simp only [Dispatch.hostWrites, List.mem_filterMap]
    exact ⟨_, hc, rfl⟩
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hm
  have hlt : n < D.pre.length := by rw [D.pre_length]; omega
  have hp := hostPre h.events (R := R) hlt
  have hk : (ex.ev n).kind = .write l w u false := by rw [hp.kind, List.getElem_append_left hn, he]
  exact ⟨n, hlt, ⟨hp.lt, by simp [MemEvent.isW, hk]⟩, by rw [hk]; rfl⟩

/-- **An input.** Event `p` of `a` reads a word of a descriptor that no invocation writes, except `a` itself
later. Then it reads what the host put there. -/
theorem read_host {O : Ownership D} {pol : SimtStepPolicy} (he : VulkanDispatchExec pol D R ex)
    (hb : fullBarriers D.prog = true) (ho : Owned O R) (hg : O.HostGrain) (hdis : Distinct D) {a : Inv D} {p : Nat}
    {e : LaneEvent} {l : MemLoc} {w : Nat} {u v : UInt64} (hp : (events R a)[p]? = some e)
    (hr : readOf e.kind = some (l, w, v)) (hc : (l, w, some u) ∈ D.cells)
    (none_ : ∀ c r g w' u', (events R c)[r]? = some g → writeOf g.kind = some (l, w', u') → c = a ∧ p < r) : v = u := by
  have h := he.staged
  obtain ⟨n, E⟩ := at_exists h.toTraced hp
  obtain ⟨m, hm, hW, kw⟩ := host_cell h.toTraced hc
  have kr : readOf (ex.ev n).kind = _ := E.read.trans hr
  have hR : ex.R n := ⟨E.lt, (read_facts kr).1⟩
  have hd := ho.disjoint h hb
  have hwd := cells_word hg hc
  have fw := write_facts kw
  simp only [fullBarriers, Bool.and_eq_true] at hb
  have hval := (epoch_disjoint_dispatch_raceFree_and_deterministic he hb.1 hd).2.2 m n hW hR
    (footprint h.layout hwd.1.1 kw kr (home_descriptor hwd.2 _ _)) (by rw [Staged.stage_pre hm, E.stage]; omega)
    (fun m' hW' hs hst hne => ?_) (fun m' hW' hs hst => ?_)
  · rw [(read_facts kr).2.2.2, fw.2.2.2] at hval; exact hval
  · exfalso
    have hm' : m' < D.pre.length := Classical.byContradiction fun hx => by
      have := (h.stage_shader (write_shader h.toTraced hW' hx)).1
      rw [hst, Staged.stage_pre hm] at this; omega
    obtain ⟨l1, w1, u1, -, k1, g1⟩ := host_write h.toTraced hm' hW'
    obtain ⟨l2, w2, u2, -, k2, g2⟩ := host_write h.toTraced hm hW
    refine hostWrites_apart hdis g1 g2 hne ?_
    have f1 := write_facts k1
    have f2 := write_facts k2
    have := sloc_distinct h.layout hs
    rw [f1.2.1, f1.2.2.1, f2.2.1, f2.2.2.1] at this
    exact this
  · have hsh := write_shader h.toTraced hW' fun hx => by rw [Staged.stage_pre hx] at hst; omega
    obtain ⟨c, r, g, G⟩ := at_of_shader h.toTraced hsh
    have hsw := same_word (O := O) h.layout hs (ho.word G (sloc_rw hs).1) (by rw [fw.2.1, fw.2.2.1]; exact hwd.1)
    have kg := G.write ▸ write_some hW'.2
    rw [hsw.1, fw.2.1] at kg
    obtain ⟨rfl, hlt⟩ := none_ c r g _ _ G.get kg
    exact .inr (po_iff.2 ⟨E.lt, G.lt, E.thread.trans G.thread.symm, by rw [E.po, G.po]; exact hlt⟩)

/-- The host's read of a cell after the dispatch. -/
theorem host_read (h : Staged D R ex) {l : MemLoc} {w : Nat} {c : Option UInt64} (hc : (l, w, c) ∈ D.cells) :
    ∃ n, ex.R n ∧ readOf (ex.ev n).kind = some (l, w, R.out l) ∧ D.stage R n = (D.shader R).length + 2 := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hc
  have hlt : 2 + i < (D.post R.out).length := by rw [post_length]; omega
  have hp := hostPost h.events (R := R) hlt
  have hk := hp.kind
  rw [List.getElem_append_right (by simp)] at hk
  simp only [List.length_cons, List.length_nil, show 2 + i - (0 + 1 + 1) = i by omega, List.getElem_map, he] at hk
  exact ⟨_, ⟨hp.lt, by simp [MemEvent.isR, hk]⟩, by rw [hk]; rfl, Staged.stage_post _⟩

/-- **An output.** If event `q` of `b` is the last write of a word of a descriptor, the host reads what it wrote. -/
theorem host_reads {O : Ownership D} {pol : SimtStepPolicy} (he : VulkanDispatchExec pol D R ex)
    (hb : fullBarriers D.prog = true) (ho : Owned O R) (hg : O.HostGrain) {b : Inv D} {q : Nat} {f : LaneEvent}
    {l : MemLoc} {w : Nat} {u : UInt64} {c : Option UInt64} (hq : (events R b)[q]? = some f)
    (hw : writeOf f.kind = some (l, w, u)) (hc : (l, w, c) ∈ D.cells)
    (last : ∀ c r g w' u', (events R c)[r]? = some g → writeOf g.kind = some (l, w', u') → c = b ∧ r ≤ q) :
    R.out l = u := by
  have h := he.staged
  obtain ⟨m, F⟩ := at_exists h.toTraced hq
  obtain ⟨n, hR, kr, hst⟩ := host_read h hc
  have kw : writeOf (ex.ev m).kind = _ := F.write.trans hw
  have hW : ex.W m := ⟨F.lt, (write_facts kw).1⟩
  have hd := ho.disjoint h hb
  have hwd := cells_word hg hc
  simp only [fullBarriers, Bool.and_eq_true] at hb
  have other : ∀ m', ex.W m' → ex.sloc m' m → D.stage R m' ≠ 0 → ∃ r g, At R ex m' b r g ∧ r ≤ q := by
    intro m' hW' hs hst
    obtain ⟨c, r, g, G⟩ := at_of_shader h.toTraced (write_shader h.toTraced hW' fun hx => hst (Staged.stage_pre hx))
    have hsw := same_word h.layout hs (ho.word G (sloc_rw hs).1) (ho.word F (sloc_rw hs).2)
    have kg := G.write ▸ write_some hW'.2
    rw [hsw.1, (write_facts kw).2.1] at kg
    obtain ⟨rfl, hle⟩ := last c r g _ _ G.get kg
    exact ⟨r, g, G, hle⟩
  have hval := (epoch_disjoint_dispatch_raceFree_and_deterministic he hb.1 hd).2.2 m n hW hR
    (footprint h.layout hwd.1.1 kw kr (home_descriptor hwd.2 _ _)) (by rw [hst]; exact (h.stage_shader F.shader).2)
    (fun m' hW' hs hst' hne => ?_) (fun m' hW' hs hst' => ?_)
  · rw [(read_facts kr).2.2.2, (write_facts kw).2.2.2] at hval; exact hval
  · obtain ⟨r, g, G, hle⟩ := other m' hW' hs (by rw [hst', F.stage]; omega)
    have hne' : r ≠ q := by rintro rfl; exact hne (at_unique h G F)
    exact po_iff.2 ⟨G.lt, F.lt, G.thread.trans F.thread.symm, by rw [G.po, F.po]; omega⟩
  · exfalso
    obtain ⟨r, g, G, hle⟩ := other m' hW' hs (by omega)
    rw [G.stage, F.stage] at hst'
    have := epochOf_mono (events R b) hle; omega

#leanspv_verify_axioms Owned.disjoint
#leanspv_verify_axioms read_shader
#leanspv_verify_axioms read_host
#leanspv_verify_axioms host_reads

end LeanSpv.Verify
