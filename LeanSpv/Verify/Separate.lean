import LeanSpv.Verify.KernelSound
import LeanSpv.Verify.Lanes
import LeanSpv.Simt.Free

/-!
# Dispatches whose lanes keep to their own words (`LeanSpv.Verify.Separate`)

`Separate` is about a dispatch with one storage buffer of 64-bit words, each of which belongs to at most one
invocation. It asks two things of each invocation on its own: that it ends whatever it loads (`Ends`), and that
alone, on the initial buffer, it ends with the buffer `G a`. `Separate.sound` concludes for every subgroup model
and every consistent execution of the Vulkan memory model: no undefined behaviour, no data race, and the host reads
from each word what the solo run of its owner left there.

The step from solo runs to consistent executions is `read_own`: a read of a word that nobody else writes returns the
invocation's own last write, or what the host put there. So the loads of an execution are those of the solo run, one
after the other (`Separate.follow`).
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec LeanSpv.Vulkan

variable {D : Dispatch} {R : D.Runs} {ex : Memory.Exec}

/-! ## Reads of own words -/

/-- **An invocation reads its own last write.** Event `q` of `a` writes the word that event `p > q` of `a` reads, and
every other write to it is one of `a`, before `q` or after `p`. -/
theorem read_own {O : Ownership D} {pol : SimtStepPolicy} (he : VulkanDispatchExec pol D R ex) (ho : Owned O R)
    {a : Inv D} {p q : Nat} {e f : LaneEvent} {l : MemLoc} {w : Nat} {u v : UInt64} (hp : (events R a)[p]? = some e)
    (hq : (events R a)[q]? = some f) (hlt : q < p) (hr : readOf e.kind = some (l, w, v))
    (hw : writeOf f.kind = some (l, w, u))
    (last : ∀ c r g w' u', (events R c)[r]? = some g → writeOf g.kind = some (l, w', u') → c = a ∧ (r ≤ q ∨ p < r)) :
    v = u := by
  have h := he.staged
  obtain ⟨n, E⟩ := at_exists h.toTraced hp
  obtain ⟨m, F⟩ := at_exists h.toTraced hq
  have kr : readOf (ex.ev n).kind = _ := E.read.trans hr
  have kw : writeOf (ex.ev m).kind = _ := F.write.trans hw
  have hW : ex.W m := ⟨F.lt, (write_facts kw).1⟩
  have hR : ex.R n := ⟨E.lt, (read_facts kr).1⟩
  have hf := footprint h.layout ((ho a q f hq).write _ _ _ hw).1.1 kw kr (by rw [F.thread, E.thread])
  have lo : ∀ {i j}, ex.sloc i j → ex.po i j → ex.locord i j := fun hs hpo =>
    locord_sameThread hs (sref_of_sloc h.events h.refs h.layout hs) hpo
  have hval : (ex.ev n).readVal = (ex.ev m).writtenVal := by
    refine readVal_eq h.consistent.wf hR hW hf fun c htr => ?_
    have htw : ex.touch c m := ⟨hW.1, (touches_congr hf c).trans htr.2⟩
    refine read_from_last_write h.consistent hW hR htw htr (lo (sloc_iff.2 ⟨c, htw, htr⟩)
      (po_iff.2 ⟨F.lt, E.lt, F.thread.trans E.thread.symm, by rw [F.po, E.po]; exact hlt⟩)) fun w' hW' ht' hne => ?_
    have hs : ex.sloc w' m := sloc_iff.2 ⟨c, ht', htw⟩
    by_cases hpre : w' < D.pre.length
    · exact .inl (h.pre_locord hpre F.shader hs hW')
    · obtain ⟨c', r, g, G⟩ := at_of_shader h.toTraced (write_shader h.toTraced hW' hpre)
      have hsw := same_word h.layout hs (ho.word G (sloc_rw hs).1) (ho.word F (sloc_rw hs).2)
      have kg := G.write ▸ write_some hW'.2
      rw [hsw.1, (write_facts kw).2.1] at kg
      obtain ⟨rfl, hx⟩ := last c' r g _ _ G.get kg
      rcases hx with hx | hx
      · have hne' : r ≠ q := by rintro rfl; exact hne (at_unique h G F)
        exact .inl (lo hs (po_iff.2 ⟨G.lt, F.lt, G.thread.trans F.thread.symm, by rw [G.po, F.po]; omega⟩))
      · exact .inr (lo (sloc_iff.2 ⟨c, htr, ht'⟩)
          (po_iff.2 ⟨E.lt, G.lt, E.thread.trans G.thread.symm, by rw [E.po, G.po]; exact hx⟩))
  rw [(read_facts kr).2.2.2, (write_facts kw).2.2.2] at hval; exact hval

/-- **A word no invocation writes** still has its initial value after the dispatch. -/
theorem host_unwritten {O : Ownership D} {pol : SimtStepPolicy} (he : VulkanDispatchExec pol D R ex)
    (hb : fullBarriers D.prog = true) (ho : Owned O R) (hg : O.HostGrain) (hdis : Distinct D) {l : MemLoc} {w : Nat}
    {u : UInt64} (hc : (l, w, some u) ∈ D.cells)
    (none_ : ∀ c (r : Nat) (g : LaneEvent) w' u', (events R c)[r]? = some g → writeOf g.kind ≠ some (l, w', u')) : R.out l = u := by
  have h := he.staged
  obtain ⟨n, hR, kr, hst⟩ := host_read h hc
  obtain ⟨m, hm, hW, kw⟩ := host_cell h.toTraced hc
  have hd := ho.disjoint h hb
  have hwd := cells_word hg hc
  have fw := write_facts kw
  simp only [fullBarriers, Bool.and_eq_true] at hb
  have hval := (epoch_disjoint_dispatch_raceFree_and_deterministic he hb.1 hd).2.2 m n hW hR
    (footprint h.layout hwd.1.1 kw kr (home_descriptor hwd.2 _ _)) (by rw [Staged.stage_pre hm, hst]; omega)
    (fun m' hW' hs hst' hne => ?_) (fun m' hW' hs hst' => ?_)
  · rw [(read_facts kr).2.2.2, fw.2.2.2] at hval; exact hval
  · exfalso
    have hm' : m' < D.pre.length := Classical.byContradiction fun hx => by
      have := (h.stage_shader (write_shader h.toTraced hW' hx)).1
      rw [hst', Staged.stage_pre hm] at this; omega
    obtain ⟨l1, w1, u1, -, k1, g1⟩ := host_write h.toTraced hm' hW'
    obtain ⟨l2, w2, u2, -, k2, g2⟩ := host_write h.toTraced hm hW
    refine hostWrites_apart hdis g1 g2 hne ?_
    have f1 := write_facts k1
    have f2 := write_facts k2
    have := sloc_distinct h.layout hs
    rw [f1.2.1, f1.2.2.1, f2.2.1, f2.2.2.1] at this
    exact this
  · exfalso
    have hsh := write_shader h.toTraced hW' fun hx => by rw [Staged.stage_pre hx] at hst'; omega
    obtain ⟨c, r, g, G⟩ := at_of_shader h.toTraced hsh
    have hsw := same_word (O := O) h.layout hs (ho.word G (sloc_rw hs).1) (by rw [fw.2.1, fw.2.2.1]; exact hwd.1)
    have kg := G.write ▸ write_some hW'.2
    rw [hsw.1, fw.2.1] at kg
    exact none_ c r g _ _ G.get kg

/-! ## Separate lanes -/

/-- The words `i` with `q a i` belong to invocation `a`. -/
structure Separate (D : Dispatch) (c : Cells) (q : Inv D → Nat → Bool) (G : Inv D → Cells) : Prop where
  mem : D.mem = ssbo c
  hostTy : D.hostTy 0 = .u64
  plain : plainProg D.prog = true
  disjoint : ∀ a b i, a ≠ b → q a i = true → q b i = false
  /-- Each invocation ends whatever it loads. -/
  ends : ∀ a, Ends (q a) D.prog D.mem ((D.start a.w a.g).core.threads a.t)
  /-- Alone, invocation `a` turns the buffer `c` into `G a`. -/
  solo : ∀ a, ∃ k F, Simt.Runs (q a) D.prog k ((D.start a.w a.g).core.threads a.t) c F (G a) ∧ F.running = false

/-- Location of word `i`. -/
def wordLoc (i : Nat) : MemLoc := ⟨.storageBuffer, 0, 8 * i⟩

/-- What the events of a lane make of the buffer `c`. -/
def replay : List LaneEvent → Cells → Cells
  | [], c => c
  | e :: es, c => replay es (match writeOf e.kind with
    | some (l, _, v) => c.set (l.byteAddr / 8) (some v.toBitVec)
    | none => c)

theorem replay_append (es fs : List LaneEvent) (c : Cells) : replay (es ++ fs) c = replay fs (replay es c) := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append, replay, ih]

theorem replay_length (es : List LaneEvent) (c : Cells) : (replay es c).length = c.length := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => simp only [replay, ih]; split <;> simp

theorem snoc_induction {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  have : ∀ l : List α, P l.reverse := by
    intro l
    induction l with
    | nil => exact h0
    | cons a l ih => rw [List.reverse_cons]; exact h1 _ _ ih
  simpa using this l.reverse

/-- Word `i` holds the last value written to it, or its first value. -/
theorem replay_word {es : List LaneEvent} {c : Cells} (i : Nat)
    (hw : ∀ e ∈ es, ∀ l w v, writeOf e.kind = some (l, w, v) → ∃ j, l = wordLoc j) :
    (∃ (r : Nat) (e : LaneEvent) (w : Nat) (v : UInt64), es[r]? = some e ∧ writeOf e.kind = some (wordLoc i, w, v) ∧
      (∀ (r' : Nat) (e' : LaneEvent) w' v', es[r']? = some e' → writeOf e'.kind = some (wordLoc i, w', v') → r' ≤ r) ∧
      (replay es c)[i]? = if i < c.length then some (some v.toBitVec) else none) ∨
    ((∀ (r' : Nat) (e' : LaneEvent) w' v', es[r']? = some e' → writeOf e'.kind ≠ some (wordLoc i, w', v')) ∧
      (replay es c)[i]? = c[i]?) := by
  induction es using snoc_induction with
  | h0 => exact .inr ⟨by simp, rfl⟩
  | h1 es e ih =>
    have ih := ih fun e he => hw e (List.mem_append_left _ he)
    have old : ∀ {r' : Nat} {e' : LaneEvent}, (es ++ [e])[r']? = some e' → es[r']? = some e' ∨ (r' = es.length ∧ e' = e) := by
      intro r' e' h
      rcases Nat.lt_or_ge r' es.length with hx | hx
      · rw [List.getElem?_append_left hx] at h; exact .inl h
      · rw [List.getElem?_append_right hx] at h
        have h0 : r' - es.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
        rw [h0] at h; simp at h; exact .inr ⟨by omega, h.symm⟩
    rw [replay_append]
    simp only [replay]
    cases hk : writeOf e.kind with
    | none =>
      have not_e : ∀ {e' : LaneEvent} {x}, e' = e → writeOf e'.kind ≠ some x := by rintro _ x rfl; rw [hk]; simp
      rcases ih with ⟨r, f, w, v, h1, h2, h3, h4⟩ | ⟨h3, h4⟩
      · refine .inl ⟨r, f, w, v, ?_, h2, fun r' e' w' v' h5 h6 => ?_, h4⟩
        · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1
        · rcases old h5 with h5 | ⟨-, h5⟩
          · exact h3 _ _ _ _ h5 h6
          · exact absurd h6 (not_e h5)
      · refine .inr ⟨fun r' e' w' v' h5 => ?_, h4⟩
        rcases old h5 with h5 | ⟨-, h5⟩
        · exact h3 _ _ _ _ h5
        · exact not_e h5
    | some x =>
      obtain ⟨l, w, v⟩ := x
      obtain ⟨j, rfl⟩ := hw e (by simp) l w v hk
      have hj : (wordLoc j).byteAddr / 8 = j := by simp [wordLoc]
      simp only [hj]
      by_cases hij : j = i
      · subst hij
        refine .inl ⟨es.length, e, w, v, by simp, hk, fun r' e' w' v' h5 _ => ?_, ?_⟩
        · have := (List.getElem?_eq_some_iff.mp h5).1; simp at this; omega
        · rw [List.getElem?_set]; simp only [ite_true, replay_length]
      · have hne : (wordLoc j) ≠ wordLoc i := by simp only [wordLoc, ne_eq, MemLoc.mk.injEq, true_and]; omega
        have not_e : ∀ {e' : LaneEvent} {w' v'}, e' = e → writeOf e'.kind ≠ some (wordLoc i, w', v') := by
          rintro _ w' v' rfl; rw [hk]; simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, hne, false_and, not_false_eq_true]
        rw [List.getElem?_set_ne hij]
        rcases ih with ⟨r, f, w, v, h1, h2, h3, h4⟩ | ⟨h3, h4⟩
        · refine .inl ⟨r, f, w, v, ?_, h2, fun r' e' w' v' h5 h6 => ?_, h4⟩
          · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1
          · rcases old h5 with h5 | ⟨-, h5⟩
            · exact h3 _ _ _ _ h5 h6
            · exact absurd h6 (not_e h5)
        · refine .inr ⟨fun r' e' w' v' h5 => ?_, h4⟩
          rcases old h5 with h5 | ⟨-, h5⟩
          · exact h3 _ _ _ _ h5
          · exact not_e h5

/-! ## A step with free memory and a step alone -/

theorem at_ssbo {c : Cells} {o : Nat} {ty : ElemTy} :
    (ssbo c).at? ⟨.storageBuffer, 0, o, ty⟩ = some (.ofWords .storageBuffer 0 .u64 c) := rfl

theorem ssbo_bound {c : Cells} {i : Nat} {b : Buffer} (h : (ssbo c).resolve ⟨.storageBuffer, 0, 8 * i, .u64⟩ = .ok b) :
    i < c.length := by
  unfold Mem.resolve at h
  rw [at_ssbo] at h
  simp only [Buffer.ofWords_length, ElemTy.bytes] at h
  split at h
  · cases h
  · split at h
    · omega
    · cases h

theorem read_word {c : Cells} {i : Nat} {v : BitVec 64} (h : (ssbo c).read ⟨.storageBuffer, 0, 8 * i, .u64⟩ = .ok v) :
    c[i]? = some (some v) := by
  have hb : i < c.length := by
    simp only [Mem.read, Res.bind_eq_ok] at h
    obtain ⟨b, h1, -⟩ := h
    exact ssbo_bound h1
  have hi : 8 * i / 8 = i := by omega
  cases hc : c[i] with
  | some w =>
    have := read_ssbo (c := c) (o := 8 * i) (v := w) (by omega) (by rw [hi, List.getElem?_eq_getElem hb, hc])
    rw [this] at h; cases h
    rw [List.getElem?_eq_getElem hb, hc]
  | none =>
    exfalso
    obtain ⟨as, bs, h1, h2, -⟩ := flatMap_elemBytes_split (ty := .u64) (List.getElem?_eq_getElem hb)
    simp only [Mem.read, Res.bind_eq_ok] at h
    obtain ⟨b, h3, h4⟩ := h
    have hr := Mem.resolve_ofWords (m := ssbo c) (p := ⟨.storageBuffer, 0, 8 * i, .u64⟩) (i := i) at_ssbo rfl hb
    rw [hr] at h3; cases h3
    simp only [Buffer.ofWords, h2, ElemTy.bytes] at h4 h1
    rw [← h1, List.drop_left, List.take_left' (by rw [elemBytes_length]; rfl), hc] at h4
    simp [elemBytes, ElemTy.bytes, List.replicate, initialized] at h4

theorem write_word {c c' : Cells} {i : Nat} {v : BitVec 64}
    (h : (ssbo c).write ⟨.storageBuffer, 0, 8 * i, .u64⟩ v = .ok (ssbo c')) : c' = c.set i (some v) := by
  have hb : i < c.length := by
    simp only [Mem.write, Res.bind_eq_ok] at h
    obtain ⟨b, h1, -⟩ := h
    exact ssbo_bound h1
  have hi : 8 * i / 8 = i := by omega
  rw [write_ssbo (by omega) (by rw [hi]; exact hb), hi] at h
  exact (ssbo_inj (Res.ok.inj h)).symm

theorem plain_pure {i : Instr} (hp : i.plain = true) (hl : ∀ r p a, i ≠ .load r p a) (hs : ∀ p v a, i ≠ .store p v a)
    {mode : MemMode} {rv : Oracle} {th : Thread} {m : Mem} {r : Thread × Mem × List Proto}
    (h : execInstr mode rv th m i = .ok r) : r.2.1 = m ∧ r.2.2 = [] := by
  cases i <;> first
    | (cases hp; done)
    | exact absurd rfl (hl _ _ _)
    | exact absurd rfl (hs _ _ _)
    | skip
  all_goals simp only [execInstr, Res.bind_eq_ok] at h
  case compositeExtract =>
    obtain ⟨v, -, h⟩ := h
    split at h
    · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩
    · cases h
  case «variable» => split at h <;> cases h; exact ⟨rfl, rfl⟩
  case convertPtrToU => obtain ⟨_, -, _, -, h⟩ := h; split at h <;> cases h; exact ⟨rfl, rfl⟩
  all_goals first
    | (cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h; cases h; exact ⟨rfl, rfl⟩)

theorem plain_mode {i : Instr} (hp : i.plain = true) (hl : ∀ r p a, i ≠ .load r p a) (rv rv' : Oracle) (th : Thread) (m : Mem) :
    execInstr .free rv th m i = execInstr .sc rv' th m i := by
  cases i <;> first
    | rfl
    | (cases hp; done)
    | exact absurd rfl (hl _ _ _)

/-- If a load returns what the buffer holds, a step with free memory is the step on the buffer. -/
theorem step_same {prog : Prog} (hpl : plainProg prog = true) {q : Nat → Bool} {th : Thread} {c c' : Cells} {M : Mem}
    (hM : SameShape (ssbo c) M) {rv rv' : Oracle} {t₂ t : Thread} {m₂ : Mem} {ev₂ ev : List Proto}
    (h₂ : laneExec prog .free rv th M = .ok (t₂, m₂, ev₂)) (h : laneExec prog .sc rv' th (ssbo c) = .ok (t, ssbo c', ev))
    (own : ∀ e ∈ ev, OwnEvent q e.1)
    (hr : ∀ e es i v x, ev₂ = e :: es → readOf e.1 = some (wordLoc i, 8, v) → q i = true → c[i]? = some (some x) → v.toBitVec = x) :
    t₂ = t ∧ ev₂ = ev ∧ c' = replay (ev.map laneEvent) c := by
  have hf := laneExec_free (prog := prog) hM rv th
  rw [h₂] at hf
  cases hx : laneExec prog .free rv th (ssbo c) with
  | ub => rw [hx] at hf; cases hf
  | ok a =>
  obtain ⟨a1, a2, a3⟩ := a
  rw [hx] at hf
  obtain ⟨e1, e2, -, -⟩ := hf
  simp only at e1 e2
  subst e1 e2
  unfold laneExec at h hx
  split at h
  · rename_i b hs
    rw [hs] at hx
    simp only [Res.bind_eq_ok] at h hx
    obtain ⟨v, g1, g2⟩ := h
    obtain ⟨v', g3, g4⟩ := hx
    rw [g1] at g3; cases g3
    simp only [Res.ok.injEq, Prod.mk.injEq] at g2 g4
    obtain ⟨rfl, g5, rfl⟩ := g2
    obtain ⟨rfl, -, rfl⟩ := g4
    exact ⟨rfl, rfl, (ssbo_inj g5).symm⟩
  · rename_i b i hs
    rw [hs] at hx
    simp only at hx
    have hi : i.plain = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hpl b (siteAt_mem hs).1) i (siteAt_mem hs).2
    by_cases hl : ∃ r p a, i = .load r p a
    · obtain ⟨r, p, acc, rfl⟩ := hl
      simp only [execInstr, Res.bind_eq_ok] at h hx
      obtain ⟨s, g1, p', g2, v, g3, g4⟩ := h
      obtain ⟨s', g5, p₂, g6, v', g7, g8⟩ := hx
      rw [g1] at g5; cases g5
      rw [g2] at g6; cases g6
      simp only [Res.ok.injEq, Prod.mk.injEq] at g4 g8
      obtain ⟨rfl, g9, rfl⟩ := g4
      obtain ⟨rfl, -, rfl⟩ := g8
      obtain rfl := ssbo_inj g9
      unfold loadCell at g3 g7
      by_cases hp : p'.isPrivate = true
      · rw [ite_eq_left hp] at g3 g7
        rw [g3] at g7; cases g7
        exact ⟨rfl, rfl, by simp only [readEvent, hp, ite_true]; rfl⟩
      · rw [ite_eq_right hp] at g3 g7
        have ev1 : ∀ v, readEvent p' v acc = [(.read p'.loc p'.ty.bytes ⟨v⟩ acc.atomic, acc)] := fun v => by
          simp only [readEvent, hp, Bool.false_eq_true, ite_false]
        obtain ⟨i, hq, hloc, hw⟩ : ∃ i, q i = true ∧ p'.loc = ⟨.storageBuffer, 0, 8 * i⟩ ∧ p'.ty.bytes = 8 :=
          own (.read p'.loc p'.ty.bytes ⟨v⟩ acc.atomic, acc) (by rw [ev1]; exact List.mem_singleton_self _)
        have hp' : p' = ⟨.storageBuffer, 0, 8 * i, .u64⟩ := by
          obtain ⟨sc, bi, o, ty⟩ := p'
          simp only [Ptr.loc, MemLoc.mk.injEq] at hloc
          obtain ⟨rfl, rfl, rfl⟩ := hloc
          cases ty <;> simp [ElemTy.bytes] at hw ⊢
        subst hp'
        have hv := read_word g3
        have : v' = v := by
          have := hr _ _ i ⟨v'⟩ v (ev1 v') rfl hq hv
          exact this
        subst this
        exact ⟨rfl, rfl, by rw [ev1]; rfl⟩
    · have hl' : ∀ r p a, i ≠ .load r p a := fun r p a e => hl ⟨r, p, a, e⟩
      rw [plain_mode hi hl' rv rv'] at hx
      rw [h] at hx
      simp only [Res.ok.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, -, rfl⟩ := hx
      refine ⟨rfl, rfl, ?_⟩
      by_cases hst : ∃ p v a, i = .store p v a
      · obtain ⟨p, x, acc, rfl⟩ := hst
        simp only [execInstr, Res.bind_eq_ok] at h
        obtain ⟨s, g1, p', g2, s', g3, v, g4, ms, g5, g6⟩ := h
        simp only [Res.ok.injEq, Prod.mk.injEq] at g6
        obtain ⟨-, g7, rfl⟩ := g6
        unfold storeCell at g5
        by_cases hp : p'.isPrivate = true
        · rw [ite_eq_left hp] at g5
          simp only [Res.bind_eq_ok] at g5
          obtain ⟨P, -, g5⟩ := g5
          cases g5
          simp only [writeEvent, hp, ite_true]
          exact (ssbo_inj g7).symm
        · rw [ite_eq_right hp] at g5
          have ev1 : writeEvent p' v acc = [(.write p'.loc p'.ty.bytes ⟨v⟩ acc.atomic, acc)] := by
            simp only [writeEvent, hp, Bool.false_eq_true, ite_false]
          obtain ⟨i, hq, hloc, hw⟩ : ∃ i, q i = true ∧ p'.loc = ⟨.storageBuffer, 0, 8 * i⟩ ∧ p'.ty.bytes = 8 :=
            own (.write p'.loc p'.ty.bytes ⟨v⟩ acc.atomic, acc) (by rw [ev1]; exact List.mem_singleton_self _)
          have hp' : p' = ⟨.storageBuffer, 0, 8 * i, .u64⟩ := by
            obtain ⟨sc, bi, o, ty⟩ := p'
            simp only [Ptr.loc, MemLoc.mk.injEq] at hloc
            obtain ⟨rfl, rfl, rfl⟩ := hloc
            cases ty <;> simp [ElemTy.bytes] at hw ⊢
          subst hp'
          simp only [Res.bind_eq_ok] at g5
          obtain ⟨P, g8, g5⟩ := g5
          cases g5
          simp only at g7; subst g7
          rw [write_word g8, ev1]
          simp [replay, laneEvent, writeOf, Ptr.loc]
      · obtain ⟨g1, g2⟩ := plain_pure hi hl' (fun p v a e => hst ⟨p, v, a, e⟩) h
        simp only at g1 g2
        rw [g2]; exact ssbo_inj g1
  · rename_i b hs
    rw [hs] at hx
    simp only [Res.bind_eq_ok] at h hx
    obtain ⟨v, g1, g2⟩ := h
    obtain ⟨v', g3, g4⟩ := hx
    rw [g1] at g3; cases g3
    simp only [Res.ok.injEq, Prod.mk.injEq] at g2 g4
    obtain ⟨rfl, g5, rfl⟩ := g2
    obtain ⟨rfl, -, rfl⟩ := g4
    exact ⟨rfl, rfl, (ssbo_inj g5).symm⟩
  · cases h

/-! ## Runs whatever is loaded -/

/-- An access to a word `i` with `q i`, or no access. -/
def OwnLane (q : Nat → Bool) (e : LaneEvent) : Prop :=
  (∀ l w v, readOf e.kind = some (l, w, v) → ∃ i, q i = true ∧ l = wordLoc i ∧ w = 8) ∧
  (∀ l w v, writeOf e.kind = some (l, w, v) → ∃ i, q i = true ∧ l = wordLoc i ∧ w = 8) ∧ isWgBarrier e.kind = false

theorem ownLane_of {q : Nat → Bool} {p : Proto} (h : OwnEvent q p.1) (hb : ∀ d s, p.1 ≠ .controlBarrier d s) :
    OwnLane q (laneEvent p) := by
  obtain ⟨k, a⟩ := p
  cases k <;> simp only [laneEvent, OwnLane, readOf, writeOf, isWgBarrier, OwnEvent] at h ⊢
  case controlBarrier d s => exact absurd rfl (hb d s)
  case read => exact ⟨by rintro _ _ _ ⟨⟩; exact h, by simp, trivial⟩
  case write => exact ⟨by simp, by rintro _ _ _ ⟨⟩; exact h, trivial⟩
  case rmw => exact ⟨by rintro _ _ _ ⟨⟩; exact h, by rintro _ _ _ ⟨⟩; exact h, trivial⟩
  all_goals exact ⟨by simp, by simp, trivial⟩

/-- In a program of plain instructions a step of `laneF` is an ordinary step. -/
theorem laneF_plain {prog : Prog} (hpl : plainProg prog = true) {M : Mem} {dec : Results} {rv : Oracle} {th : Thread}
    (hr : th.running = true) : laneF prog M dec rv th = match laneExec prog .free rv th M with
      | .ub _ => none
      | .ok (th', _, evs) => some (th'.bump evs, evs.map laneEvent) := by
  have key : ∀ {b i}, siteAt prog th.dyn.label th.pc = some (.instr b i) → i.plain = true := fun hs =>
    List.all_eq_true.mp (List.all_eq_true.mp hpl _ (siteAt_mem hs).1) _ (siteAt_mem hs).2
  unfold laneF
  rw [hr]
  split
  · rename_i h; cases h
  · rename_i hs; have := key hs; cases this
  · rename_i hs; have := key hs; cases this
  · rfl

theorem ends_run {prog : Prog} (hpl : plainProg prog = true) {q : Nat → Bool} {M : Mem} {dec : Results} {o : Nat → Oracle}
    {th₀ : Thread} {th : Thread} (h : Ends q prog M th) : ∀ {j : Nat} {es : List LaneEvent},
    laneN prog M dec o j th₀ = some (th, es) → (∀ e ∈ es, OwnLane q e) →
    ∃ K r, laneN prog M dec o K th₀ = some r ∧ r.1.running = false ∧ ∀ e ∈ r.2, OwnLane q e := by
  induction h with
  | stop hr => intro j es h1 h2; exact ⟨j, _, h1, hr, h2⟩
  | @step th hr r h1 h2 _ ih =>
    intro j es h3 h4
    refine ih (o j) (j := j + 1) (es := es ++ (r (o j)).2.2.map laneEvent) ?_ fun e he => ?_
    · simp only [laneN, h3, laneF_plain hpl hr, h1]
    · rcases List.mem_append.mp he with he | he
      · exact h4 e he
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact ownLane_of (h2 _ p hp) (laneExec_kind (h1 (o j)) p hp)

theorem laneN_prefix {prog : Prog} {M : Mem} {dec : Results} {o : Nat → Oracle} {th₀ : Thread} {j : Nat}
    {r : Thread × List LaneEvent} (hj : laneN prog M dec o j th₀ = some r) : ∀ {K : Nat} {r' : Thread × List LaneEvent},
    j ≤ K → laneN prog M dec o K th₀ = some r' → ∃ rest, r'.2 = r.2 ++ rest
  | 0, r', hle, h => by
    obtain rfl : j = 0 := by omega
    rw [hj] at h; cases h; exact ⟨[], by simp⟩
  | K + 1, r', hle, h => by
    rcases Nat.lt_or_ge K j with hx | hx
    · obtain rfl : j = K + 1 := by omega
      rw [hj] at h; cases h; exact ⟨[], by simp⟩
    · simp only [laneN] at h
      split at h
      · cases h
      · rename_i th' es h1
        split at h
        · cases h
        · cases h
          obtain ⟨rest, hrest⟩ := laneN_prefix hj hx h1
          simp only at hrest; exact ⟨rest ++ _, by rw [hrest, List.append_assoc]⟩

/-- The first event of a plain step does not both read and write. -/
theorem read_not_write {prog : Prog} {rv : Oracle} {th : Thread} {M : Mem} {t : Thread} {m : Mem} {e : Proto}
    {es : List Proto} (h : laneExec prog .free rv th M = .ok (t, m, e :: es)) (hpl : plainProg prog = true)
    {x y : MemLoc × Nat × UInt64} (hr : readOf e.1 = some x) : writeOf (laneEvent e).kind ≠ some y := by
  unfold laneExec at h
  split at h
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h
  · rename_i b i hs
    have hi : i.plain = true := List.all_eq_true.mp (List.all_eq_true.mp hpl b (siteAt_mem hs).1) i (siteAt_mem hs).2
    by_cases hl : ∃ r p a, i = .load r p a
    · obtain ⟨r, p, acc, rfl⟩ := hl
      simp only [execInstr, Res.bind_eq_ok] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h
      simp only [Res.ok.injEq, Prod.mk.injEq] at h
      have := h.2.2
      unfold readEvent at this
      split at this
      · cases this
      · cases this; simp [laneEvent, writeOf]
    · by_cases hst : ∃ p v a, i = .store p v a
      · obtain ⟨p, v, acc, rfl⟩ := hst
        simp only [execInstr, Res.bind_eq_ok] at h
        obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
        simp only [Res.ok.injEq, Prod.mk.injEq] at h
        have := h.2.2
        unfold writeEvent at this
        split at this
        · cases this
        · cases this; simp [readOf] at hr
      · have := (plain_pure hi (fun r p a e => hl ⟨r, p, a, e⟩) (fun p v a e => hst ⟨p, v, a, e⟩) h).2
        cases this
  · simp only [Res.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h; cases h
  · cases h

/-! ## The dispatch -/

namespace Separate

variable {c : Cells} {q : Inv D → Nat → Bool} {G : Inv D → Cells}

/-- No instruction is a subgroup instruction. -/
theorem no_meeting {prog : Prog} (h : plainProg prog = true) (x : Dyn × Nat) : ¬ Meeting prog x := by
  intro hm
  unfold Meeting classAt at hm
  split at hm
  · cases hm
  · cases hm
  · rename_i hs
    have := List.all_eq_true.mp (List.all_eq_true.mp h _ (siteAt_mem hs).1) _ (siteAt_mem hs).2
    rename_i i
    cases i <;> first | (cases hm; done) | (cases this; done)
  · cases hm

open Classical in
/-- Each word is owned by the invocation that uses it. -/
noncomputable def owner (q : Inv D → Nat → Bool) : Ownership D where
  grain _ b := (D.hostTy b).bytes
  owner l _ := if h : ∃ a, q a (l.byteAddr / 8) = true then some h.choose else none

theorem owner_eq (h : Separate D c q G) {a : Inv D} {i : Nat} (hi : q a i = true) (z : Nat × Nat) :
    (owner q).owner (wordLoc i) z = some a := by
  have e : (wordLoc i).byteAddr / 8 = i := by simp [wordLoc]
  have hx : ∃ a, q a ((wordLoc i).byteAddr / 8) = true := ⟨a, by rw [e]; exact hi⟩
  simp only [owner, hx, dite_true, Option.some.injEq]
  refine Classical.byContradiction fun hne => ?_
  have h1 : q hx.choose i = true := (congrArg (q hx.choose) e).symm.trans hx.choose_spec
  rw [h.disjoint _ a i hne h1] at hi; cases hi

theorem own_ok (h : Separate D c q G) {a : Inv D} {e : LaneEvent} (ho : OwnLane (q a) e) (s : Nat) : (owner q).Ok a s e := by
  have word : ∀ i, (owner q).Word (wordLoc i) 8 := fun i =>
    ⟨by decide, by show 8 = (D.hostTy 0).bytes; rw [h.hostTy]; rfl, ⟨i, rfl⟩⟩
  have handed : ∀ i (f : Bool), Handed (wordLoc i) e f := fun i f hc => by cases hc
  constructor
  · intro l w v hr
    obtain ⟨i, h1, rfl, rfl⟩ := ho.1 _ _ _ hr
    exact ⟨word i, handed i _, .inr (h.owner_eq h1 _)⟩
  · intro l w v hw
    obtain ⟨i, h1, rfl, rfl⟩ := ho.2.1 _ _ _ hw
    exact ⟨word i, handed i _, h.owner_eq h1 _⟩

theorem certified (h : Separate D c q G) :
    Certified D D.mem (fun _ _ _ => .scalar .poison) (fun _ _ _ _ => false) (owner q) where
  extent := rfl
  barriers := by
    simp only [fullBarriers, allInstrs, Bool.and_eq_true, List.all_eq_true]
    constructor <;> intro b hb i hi <;>
      · have := List.all_eq_true.mp (List.all_eq_true.mp h.plain b hb) i hi
        cases i <;> first | rfl | (cases this; done)
  meets w g := by
    refine ⟨fun t o => ?_, fun _ _ x _ _ hm => absurd hm (no_meeting h.plain x), fun _ _ _ _ hf => (by cases hf),
      fun _ _ x _ _ _ _ hm => absurd hm (no_meeting h.plain x), fun _ _ _ _ _ _ _ _ _ hf => (by cases hf),
      fun _ _ _ _ _ _ _ _ _ _ _ hf => (by cases hf)⟩
    obtain ⟨K, r, h1, h2, -⟩ := ends_run h.plain (h.ends ⟨w, g, t⟩) (j := 0) (es := []) (o := o)
      (dec := fun _ _ => .scalar .poison) rfl (by simp)
    exact ⟨K, r, h1, h2⟩
  owned a o K r hr hf p e he := by
    obtain ⟨K', r', h1, h2, h3⟩ := ends_run h.plain (h.ends a) (j := 0) (es := []) (o := o)
      (dec := fun _ _ => .scalar .poison) rfl (by simp)
    have : r = r' := by
      rcases laneN_final h1 h2 hr with h4 | h4
      · rw [h4.2] at hf; cases hf
      · exact h4.2
    subst this
    exact h.own_ok (h3 e (List.mem_of_getElem? he)) _

variable {pol : SimtStepPolicy}

/-- A word of the buffer, as the host sees it. -/
theorem cell (h : Separate D c q G) {i : Nat} {v : Option (BitVec 64)} (hv : c[i]? = some v) :
    (wordLoc i, 8, v.map (⟨·⟩)) ∈ D.cells := by
  have := mem_cells (D := D) (sc := .storageBuffer) (bi := 0) (cs := c) (i := i) (c := v)
    (by rw [h.mem, h.hostTy]; exact List.mem_singleton_self _) rfl (by rw [h.hostTy]; exact fun _ _ => ElemTy.trunc_u64 _) hv
  rw [h.hostTy] at this
  simpa only [wordLoc, ElemTy.bytes, Nat.mul_comm] using this

theorem distinct (h : Separate D c q G) : Distinct D := by
  unfold Distinct; rw [h.mem]; simp [ssbo]

/-- The invocation that accesses word `i` is its owner. -/
theorem unique (h : Separate D c q G) (ho : ∀ a, ∀ e ∈ events R a, OwnLane (q a) e) {a b : Inv D} {i r : Nat} {g : LaneEvent}
    {w : Nat} {u : UInt64} (hi : q a i = true) (hg : (events R b)[r]? = some g) (hw : writeOf g.kind = some (wordLoc i, w, u)) :
    b = a := by
  obtain ⟨j, h1, h2, -⟩ := (ho b g (List.mem_of_getElem? hg)).2.1 _ _ _ hw
  have : j = i := by simp only [wordLoc, MemLoc.mk.injEq, true_and] at h2; omega
  subst this
  refine Classical.byContradiction fun hne => ?_
  rw [h.disjoint b a j hne h1] at hi; cases hi

/-- **The run of an invocation in a consistent execution is its solo run**: after `j` steps it is where the solo run is
on the buffer that its events so far have made of `c`. -/
theorem follow (h : Separate D c q G) (he : VulkanDispatchExec pol D R ex) (hO : Owned (owner q) R)
    (ho : ∀ a, ∀ e ∈ events R a, OwnLane (q a) e) (a : Inv D) {o : Nat → Oracle} {dec : Results} {K : Nat}
    {r : Thread × List LaneEvent} (hr : laneN D.prog D.mem dec o K ((D.start a.w a.g).core.threads a.t) = some r)
    (hev : r.2 = events R a) : ∀ {j : Nat} {th : Thread} {es : List LaneEvent}, j ≤ K →
      laneN D.prog D.mem dec o j ((D.start a.w a.g).core.threads a.t) = some (th, es) →
      ∃ k F cj, Simt.Runs (q a) D.prog k th cj F (G a) ∧ F.running = false ∧ Agree (q a) cj (replay es c)
  | 0, th, es, _, hj => by
    cases hj
    obtain ⟨k, F, h1, h2⟩ := h.solo a
    exact ⟨k, F, c, h1, h2, .refl _ _⟩
  | j + 1, th, es, hle, hj => by
    have hj' := hj
    simp only [laneN] at hj
    split at hj
    · cases hj
    rename_i th₁ es₁ h1
    split at hj
    · cases hj
    rename_i th₂ es₂ h2
    cases hj
    have hrun : th₁.running = true := laneF_running (rv := o j) (by rw [h2]; rfl)
    obtain ⟨k, F, cj, h3, h4, h5⟩ := h.follow he hO ho a hr hev (by omega) h1
    cases h3 with
    | refl => rw [hrun] at h4; cases h4
    | @head k' _ thn _ _ cn _ _ hs hrest =>
    obtain ⟨t, d', ev, g1, g2, g3, g4, -⟩ := hs _ h5 0
    rw [laneF_plain h.plain hrun] at h2
    split at h2
    · cases h2
    rename_i t₂ m₂ ev₂ h6
    cases h2
    obtain ⟨rest, hrest'⟩ := laneN_prefix hj' hle hr
    rw [hev] at hrest'
    have hM : SameShape (ssbo (replay es₁ c)) D.mem := by
      rw [h.mem]; simp only [SameShape, ssbo, List.map_cons, List.map_nil, bufShape, frozen, Buffer.ofWords_length, replay_length]
      rfl
    obtain ⟨rfl, rfl, rfl⟩ := step_same h.plain hM h6 g1 g3 (by
      intro e es' i v x hev₂ hre hqi hx
      subst hev₂
      -- the event is number `es₁.length` of the invocation
      have hp : (events R a)[es₁.length]? = some (laneEvent e) := by
        rw [hrest']; simp
      have old : ∀ {r : Nat} {f : LaneEvent}, r < es₁.length → (events R a)[r]? = some f → es₁[r]? = some f := by
        intro r f hr' hf
        rw [hrest', List.append_assoc, List.getElem?_append_left hr'] at hf; exact hf
      have new : ∀ {r : Nat} {f : LaneEvent}, es₁[r]? = some f → (events R a)[r]? = some f := by
        intro r f hf
        rw [hrest', List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]; exact hf
      have hown : ∀ e ∈ es₁, ∀ l w v, writeOf e.kind = some (l, w, v) → ∃ j, l = wordLoc j := by
        intro f hf l w v hw
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hf
        obtain ⟨i', -, h7, -⟩ := (ho a f (List.mem_of_getElem? (new hn))).2.1 l w v hw
        exact ⟨i', h7⟩
      rcases replay_word (c := c) i hown with ⟨r', f, w, u, f1, f2, f3, f4⟩ | ⟨f3, f4⟩
      · have hlt := (List.getElem?_eq_some_iff.mp f1).1
        have hw8 : w = 8 := by
          obtain ⟨_, -, -, h8⟩ := (ho a f (List.mem_of_getElem? (new f1))).2.1 _ _ _ f2; exact h8
        subst hw8
        have hv : v = u := by
          refine read_own he hO hp (new f1) hlt hre f2 fun b r'' g w' u' hg hw => ?_
          obtain rfl := h.unique ho hqi hg hw
          refine ⟨rfl, ?_⟩
          rcases Nat.lt_trichotomy r'' es₁.length with hx' | hx' | hx'
          · exact .inl (f3 _ _ _ _ (old hx' hg) hw)
          · subst hx'
            rw [hp] at hg; cases hg
            exact absurd hw (read_not_write h6 h.plain hre)
          · exact .inr hx'
        rw [f4] at hx
        split at hx
        · simp only [Option.some.injEq] at hx; rw [hv]; exact hx
        · cases hx
      · rw [f4] at hx
        have hv : v = ⟨x⟩ := by
          refine read_host he h.certified.barriers hO (fun _ _ _ => rfl) h.distinct hp hre (h.cell hx) fun b r'' g w' u' hg hw => ?_
          obtain rfl := h.unique ho hqi hg hw
          refine ⟨rfl, ?_⟩
          rcases Nat.lt_trichotomy r'' es₁.length with hx' | hx' | hx'
          · exact absurd hw (f3 _ _ _ _ (old hx' hg))
          · subst hx'
            rw [hp] at hg; cases hg
            exact absurd hw (read_not_write h6 h.plain hre)
          · exact hx'
        rw [hv])
    subst g2
    exact ⟨k', F, cn, hrest, h4, by rw [replay_append]; exact g4⟩

/-- What a dispatch of separate lanes does, whatever the subgroup model and the execution. -/
theorem sound (h : Separate D c q G) :
    (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
      (∀ a i v, q a i = true → (G a)[i]? = some (some v) → R.out (wordLoc i) = ⟨v⟩) ∧
      ∀ i v, (∀ a, q a i = false) → c[i]? = some (some v) → R.out (wordLoc i) = ⟨v⟩ := by
  refine ⟨h.certified.safe, fun {pol R ex} he => ?_⟩
  have hO := h.certified.owned_runs he
  obtain ⟨o, h1, -⟩ := h.certified.runs he
  have hb := h.certified.barriers
  have ho : ∀ a, ∀ e ∈ events R a, OwnLane (q a) e := by
    intro a e hm
    obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    obtain ⟨K', r', h2, h3, h4⟩ := ends_run h.plain (h.ends a) (j := 0) (es := []) (o := o a)
      (dec := fun _ _ => .scalar .poison) rfl (by simp)
    rcases laneN_final h2 h3 hr with h5 | h5
    · rw [h5.2] at hf; cases hf
    · rw [← hev, h5.2] at hm; exact h4 e hm
  refine ⟨(h.certified.raceFree he).1, (h.certified.raceFree he).2, fun a i v hi hv => ?_, fun i v hi hv => ?_⟩
  · obtain ⟨K, r, hr, hf, hev⟩ := h1 a
    obtain ⟨k, F, cj, h2, h3, h4⟩ := h.follow he hO ho a hr hev (Nat.le_refl K) hr
    have hcj : (replay (events R a) c)[i]? = some (some v) := by
      cases h2 with
      | refl => rw [← hev, h4.own i hi]; exact hv
      | head hx _ _ => rw [hf] at hx; cases hx
    have hlen : i < c.length := by
      have := (List.getElem?_eq_some_iff.mp hcj).1; rwa [replay_length] at this
    rcases replay_word (es := events R a) (c := c) i (fun f hf l w v hw => by
      obtain ⟨i', -, h7, -⟩ := (ho a f hf).2.1 l w v hw; exact ⟨i', h7⟩) with ⟨r', f, w, u, f1, f2, f3, f4⟩ | ⟨f3, f4⟩
    · rw [f4, ite_eq_left hlen] at hcj
      have hw8 : w = 8 := by
        obtain ⟨_, -, -, h8⟩ := (ho a f (List.mem_of_getElem? f1)).2.1 _ _ _ f2; exact h8
      subst hw8
      rw [host_reads he hb hO (fun _ _ _ => rfl) f1 f2 (h.cell (List.getElem?_eq_getElem hlen))
        fun b r'' g w' u' hg hw => by
          obtain rfl := h.unique ho hi hg hw
          exact ⟨rfl, f3 _ _ _ _ hg hw⟩]
      simp only [Option.some.injEq] at hcj
      rw [← hcj]
    · rw [f4] at hcj
      refine host_unwritten he hb hO (fun _ _ _ => rfl) h.distinct (h.cell hcj) fun b r'' g w' u' hg hw => ?_
      obtain rfl := h.unique ho hi hg hw
      exact f3 _ _ _ _ hg hw
  · refine host_unwritten he hb hO (fun _ _ _ => rfl) h.distinct (h.cell hv) fun b r'' g w' u' hg hw => ?_
    obtain ⟨j, h2, h3, -⟩ := (ho b g (List.mem_of_getElem? hg)).2.1 _ _ _ hw
    have : j = i := by simp only [wordLoc, MemLoc.mk.injEq, true_and] at h3; omega
    subst this
    rw [hi b] at h2; cases h2

end Separate

#leanspv_verify_axioms read_own
#leanspv_verify_axioms Separate.sound

end LeanSpv.Verify
