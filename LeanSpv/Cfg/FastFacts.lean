import LeanSpv.Cfg.FastCfg

/-!
# What the tables of the fast checker mean (`LeanSpv.Cfg.FastFacts`)

Every set that `Facts.make` computes, stated in terms of the path-defined relations and the constructs of
`Cfg.StructuredCfg`: `Facts.Ok`.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Core.Bits

attribute [-instance] UInt32.instDecidableForall UInt32.instDecidableExists

variable {ι : Type} {g : Fn ι} {p : Id → Nat}

/-! ## Blocks and their numbers -/

/-- `p` numbers the blocks of `g`, whose labels are distinct and whose edges stay in `g`. -/
structure Numbered (g : Fn ι) (p : Id → Nat) : Prop where
  nonempty : g.blocks ≠ []
  nodup    : g.labels.Nodup
  edges    : ∀ a ∈ g.labels, ∀ b ∈ g.structSucc a, b ∈ g.labels
  inj      : Rep.Inj (· ∈ g.labels) p
  lt       : ∀ a ∈ g.labels, p a < g.blocks.length
  onto     : ∀ i < g.blocks.length, ∃ a ∈ g.labels, p a = i

theorem block?_label (hn : g.labels.Nodup) {b : Block ι} (hb : b ∈ g.blocks) : g.block? b.label = some b := by
  unfold Fn.block?
  unfold Fn.labels at hn
  generalize g.blocks = l at hn hb
  induction l with
  | nil => cases hb
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hb with rfl | h
    · simp
    · have : x.label ≠ b.label := fun he => hn.1 (he ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih hn.2 h

theorem mergeOf_eq {a : Id} {b : Block ι} (h : g.block? a = some b) : g.mergeOf a = b.merge.merge? := by
  simp only [Fn.mergeOf, h]; cases b.merge <;> rfl

theorem contOf_eq {a : Id} {b : Block ι} (h : g.block? a = some b) : g.contOf a = b.merge.cont? := by
  simp only [Fn.contOf, h]; cases b.merge <;> rfl

theorem succs_eq {a : Id} {b : Block ι} (h : g.block? a = some b) : g.succs a = b.term.succs := by
  simp only [Fn.succs, h]

/-- The node of a label. -/
def nodeOf (g : Fn ι) (p : Id → Nat) (a : Id) : Node where
  pos := p a
  succ := (g.succs a).map p
  ids := g.succs a
  merge := (g.mergeOf a).map p
  cont := (g.contOf a).map p
  switch := Rules.isSwitch g a

theorem nodes_eq (hn : g.labels.Nodup) : g.blocks.map (mkNode p) = g.labels.map (nodeOf g p) := by
  unfold Fn.labels
  rw [List.map_map]
  refine List.map_congr_left fun b hb => ?_
  have h := block?_label hn hb
  have hs : b.term.isSwitch = Rules.isSwitch g b.label := by
    simp only [Rules.isSwitch, h]; cases b.term <;> rfl
  simp only [mkNode, Function.comp, nodeOf, mergeOf_eq h, contOf_eq h, succs_eq h, hs]

theorem mem_structSucc {a b : Id} : b ∈ g.structSucc a ↔ b ∈ g.succs a ∨ g.mergeOf a = some b ∨ g.contOf a = some b := by
  simp [Fn.structSucc]

theorem structSucc_nodeOf (a : Id) : (nodeOf g p a).structSucc = (g.structSucc a).map p := by
  simp only [Node.structSucc, nodeOf, Fn.structSucc, List.map_append]
  cases g.mergeOf a <;> cases g.contOf a <;> rfl

namespace Numbered

variable (H : Numbered g p)
include H

theorem succ_mem {a b : Id} (ha : a ∈ g.labels) (h : b ∈ g.succs a) : b ∈ g.labels := H.edges a ha b (mem_structSucc.mpr (.inl h))
theorem merge_mem {a b : Id} (ha : a ∈ g.labels) (h : g.mergeOf a = some b) : b ∈ g.labels :=
  H.edges a ha b (mem_structSucc.mpr (.inr (.inl h)))
theorem cont_mem {a b : Id} (ha : a ∈ g.labels) (h : g.contOf a = some b) : b ∈ g.labels :=
  H.edges a ha b (mem_structSucc.mpr (.inr (.inr h)))

theorem eq_iff {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) : p a = p b ↔ a = b := ⟨H.inj a b ha hb, fun h => h ▸ rfl⟩

theorem entry_mem : g.entry ∈ g.labels := by
  have := H.nonempty
  unfold Fn.entry Fn.labels
  cases h : g.blocks with
  | nil => exact absurd h this
  | cons b l => simp

theorem table_get {β : Type} (f : Node → β) {a : Id} (ha : a ∈ g.labels) :
    (table (·.pos) f (g.labels.map (nodeOf g p))).get? (p a) = some (f (nodeOf g p a)) := by
  refine get?_table (p := (·.pos)) (x := nodeOf g p a) ?_ (List.mem_map_of_mem ha)
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  rw [H.inj a b ha hb hxy]

theorem table_at {f : Node → Nat} {a : Id} (ha : a ∈ g.labels) :
    at0 (table (·.pos) f (g.labels.map (nodeOf g p))) (p a) = f (nodeOf g p a) := by simp only [at0, H.table_get f ha]

omit H in
theorem select_rep {f : Node → Bool} : Rep (· ∈ g.labels) p (Facts.select (g.labels.map (nodeOf g p)) f) fun a => f (nodeOf g p a) = true := by
  intro i
  simp only [Facts.select, testBit_orAll, Nat.zero_testBit, Bool.false_or, List.any_map, List.any_eq_true, Function.comp]
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · rename_i hf; exact ⟨a, ha, by simpa [nodeOf] using h, hf⟩
    · simp at h
  · rintro ⟨a, ha, rfl, hf⟩
    exact ⟨a, ha, by rw [ite_eq_left hf]; simp [nodeOf]⟩

/-- An inverted relation. `l` are the labels it is taken over. -/
theorem inverse_rep {f : Node → List Nat} {r : Id → List Id} {l : List Id} (hl : ∀ a ∈ l, a ∈ g.labels)
    (hf : ∀ a ∈ l, f (nodeOf g p a) = (r a).map p) (hr : ∀ a ∈ l, ∀ b ∈ r a, b ∈ g.labels) {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (Facts.inverse (l.map (nodeOf g p)) f) (p b)) fun a => a ∈ l ∧ b ∈ r a := by
  intro i
  simp only [Facts.inverse, testBit_gather, at0_leaf, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, k, hk, rfl⟩, h1, h2⟩
    rw [hf a ha, List.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    simp only [testBit_bit, decide_eq_true_eq] at h1 h2
    have := H.inj c b (hr a ha c hc) hb h1
    subst this
    exact ⟨a, hl a ha, h2, ha, hc⟩
  · rintro ⟨a, ha, rfl, hal, hab⟩
    exact ⟨_, ⟨_, ⟨a, hal, rfl⟩, p b, by rw [hf a hal]; exact List.mem_map_of_mem hab, rfl⟩, rfl, by simp [nodeOf]⟩

end Numbered

/-! ## Parts -/

theorem testBit_part {w k r i : Nat} : (part w k r).testBit i = (decide (i < w) && r.testBit (k * w + i)) := by
  simp only [part, Nat.testBit_and, Nat.testBit_shiftRight, testBit_below, Bool.and_comm]

theorem digits {w j k a b : Nat} (ha : a < w) (hb : b < w) (h : j * w + a = k * w + b) : j = k ∧ a = b := by
  have e1 : (j * w + a) / w = j := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha]; omega
  have e2 : (k * w + b) / w = k := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; omega
  have : j = k := by rw [← e1, h, e2]
  subst this
  exact ⟨rfl, by omega⟩

/-- Position `p a` in part `k`. -/
def inPart (w : Nat) (p : Id → Nat) (c : Nat × Id) : Nat := c.1 * w + p c.2

theorem inPart_inj {w : Nat} {L : Id → Prop} (hp : Rep.Inj L p) (hlt : ∀ a, L a → p a < w) :
    Rep.Inj (fun c : Nat × Id => L c.2) (inPart w p) := by
  rintro ⟨j, a⟩ ⟨k, b⟩ ha hb h
  obtain ⟨h1, h2⟩ := digits (hlt a ha) (hlt b hb) h
  exact Prod.ext h1 (hp a b ha hb h2)

section
variable {w : Nat} {L : Id → Prop} (hlt : ∀ a, L a → p a < w)
include hlt

/-- A part of a set of pairs. -/
theorem Rep.part {s k : Nat} {P : Nat × Id → Prop} (h : Rep (fun c : Nat × Id => L c.2) (inPart w p) s P) :
    Rep L p (Cfg.part w k s) fun a => P (k, a) := by
  intro i
  rw [testBit_part, Bool.and_eq_true, decide_eq_true_eq, h]
  constructor
  · rintro ⟨h1, ⟨j, a⟩, ha, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := digits (hlt a ha) h1 h2
    exact ⟨a, ha, rfl, h3⟩
  · rintro ⟨a, ha, rfl, h1⟩
    exact ⟨hlt a ha, (k, a), ha, rfl, h1⟩

omit hlt in
theorem Rep.shift {s : Nat} {P : Id → Prop} (w k : Nat) (h : Rep L p s P) :
    Rep (fun c : Nat × Id => L c.2) (inPart w p) (s <<< (k * w)) fun c => c.1 = k ∧ P c.2 := by
  intro i
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, h]
  constructor
  · rintro ⟨h1, a, ha, h2, h3⟩
    exact ⟨(k, a), ha, by simp only [inPart]; omega, rfl, h3⟩
  · rintro ⟨⟨j, a⟩, ha, rfl, h1, h2⟩
    simp only at h1; subst h1
    exact ⟨by simp only [inPart]; omega, a, ha, by simp only [inPart]; omega, h2⟩

omit hlt in
theorem spread_rep {s : Nat} {P : Id → Prop} (h : Rep L p s P) :
    Rep (fun c : Nat × Id => L c.2) (inPart w p) (spread w s) fun c => c.1 < 4 ∧ P c.2 := by
  have h0 := Rep.shift w 0 h
  have h1 := Rep.shift w 1 h
  rw [Nat.zero_mul, Nat.shiftLeft_zero] at h0
  rw [Nat.one_mul] at h1
  refine (((h0.or h1).or (Rep.shift w 2 h)).or (Rep.shift w 3 h)).congr ?_
  rintro ⟨k, a⟩ _
  simp only
  constructor
  · rintro (((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩) <;> exact ⟨by omega, h'⟩
  · rintro ⟨h, h'⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, h']

theorem heads_rep {s : Nat} {P : Nat × Id → Prop} (h : Rep (fun c : Nat × Id => L c.2) (inPart w p) s P) :
    Rep L p (heads w s) fun a => ∃ k < 4, P (k, a) := by
  refine (((Rep.part hlt (k := 0) h |>.or (Rep.part hlt (k := 1) h)).or (Rep.part hlt (k := 2) h)).or (Rep.part hlt (k := 3) h)).congr fun a _ => ?_
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  · rintro ⟨k, hk, h⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [h]

end

section
variable {α : Type} {L : α → Prop} {q : α → Nat} (hq : Rep.Inj L q)
include hq

omit hq in
theorem keepIf_rep {s : Nat} {P : α → Prop} {f : Nat → Bool} (h : Rep L q s P) :
    Rep L q (keepIf f s) fun a => P a ∧ f (q a) = true := by
  refine (h.bind (R := fun a b => f (q a) = true ∧ b = a) fun a ha _ => ?_).congr fun b hb => ?_
  · by_cases hf : f (q a) = true
    · rw [ite_eq_left hf]; exact (Rep.bit ha).congr fun b _ => by simp [hf]
    · rw [ite_eq_right hf]; exact Rep.zero.congr fun b _ => by simp [hf]
  · constructor
    · rintro ⟨a, _, h1, h2, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨b, hb, h1, h2, rfl⟩

theorem innermost_rep {sig : Nat → Nat} {s : Nat} {P : α → Prop} {Q : α → α → Prop} (h : Rep L q s P)
    (hs : ∀ a, L a → P a → Rep L q (sig (q a)) fun b => Q b a) :
    Rep L q (innermost sig s) fun a => P a ∧ ∀ b, L b → P b → b = a ∨ ¬ Q a b := by
  refine (h.diff (h.bind (R := fun a b => Q b a ∧ ¬ b = a) fun a ha hP => (hs a ha hP).diff (Rep.bit ha) hq) hq).congr fun a _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun b hb hPb => ?_⟩
    by_cases he : b = a
    · exact .inl he
    · exact .inr fun hQ => h2 ⟨b, hb, hPb, hQ, fun h => he h.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨b, hb, hPb, hQ, hne⟩
    rcases h2 b hb hPb with h | h
    · exact hne h.symm
    · exact h hQ

end

theorem image_rep {α β : Type} {L : α → Prop} {q : α → Nat} {L' : β → Prop} {q' : β → Nat} {f : Nat → Nat} {r : α → β}
    {s : Nat} {P : α → Prop} (h : Rep L q s P) (hf : ∀ a, L a → P a → L' (r a) ∧ f (q a) = q' (r a)) :
    Rep L' q' (Facts.image f s) fun b => ∃ a, L a ∧ P a ∧ b = r a := by
  refine h.bind fun a ha hP => ?_
  rw [(hf a ha hP).2]
  exact Rep.bit (hf a ha hP).1

/-! ## Solutions of the equations as statements about paths -/

theorem PathIn.last_ok {α : Type} {next : α → List α} {ok : α → Bool} {a b : α} (h : PathIn next ok a b) : ok b = true := by
  cases h <;> assumption

theorem PathIn.last_mem {α : Type} {next : α → List α} {ok : α → Bool} {L : α → Prop} (hL : ∀ a, L a → ∀ b ∈ next a, L b)
    {a b : α} (ha : L a) (h : PathIn next ok a b) : L b := by
  induction h with
  | refl => exact ha
  | tail _ hn _ ih => exact hL _ ih _ hn

theorem PathIn.congr_ok {α : Type} {next : α → List α} {ok ok' : α → Bool} {L : α → Prop} (hL : ∀ a, L a → ∀ b ∈ next a, L b)
    (ho : ∀ a, L a → ok a = ok' a) {a b : α} (ha : L a) : PathIn next ok a b ↔ PathIn next ok' a b := by
  suffices ∀ {ok ok' : α → Bool}, (∀ a, L a → ok a = ok' a) → PathIn next ok a b → PathIn next ok' a b from
    ⟨this ho, this fun a h => (ho a h).symm⟩
  intro ok ok' ho h
  induction h with
  | refl h => exact .refl (ho _ ha ▸ h)
  | tail hp hn h ih => exact .tail ih hn (ho _ (hL _ (hp.last_mem hL ha) _ hn) ▸ h)

/-- Equations over predecessors: a number leaves a node when a path from `a` leads there. -/
theorem leaves_forward {es : List Eqn} {i : Nat} {next : Id → List Id} {ok : Id → Bool} {L : Id → Prop} {a : Id}
    (hp : Rep.Inj L p) (hL : ∀ a, L a → ∀ b ∈ next a, L b) (ha : L a)
    (h1 : ∀ e ∈ es, ∃ x, L x ∧ e.key = p x ∧ (e.keep.testBit i = false → x = a ∧ ok x = true) ∧ (e.hold.testBit i = false → ok x = true) ∧
      ∀ y ∈ e.nbrs, ∃ z, L z ∧ y = p z ∧ x ∈ next z)
    (h2 : ∀ x, L x → ok x = true → ∃ e ∈ es, e.key = p x ∧ (x = a → e.keep.testBit i = false) ∧ e.hold.testBit i = false ∧
      ∀ z, L z → x ∈ next z → p z ∈ e.nbrs) {b : Id} (hb : L b) :
    Leaves es i (p b) ↔ PathIn next ok a b := by
  constructor
  · intro h
    generalize hk : p b = k at h
    induction h generalizing b with
    | @drop e he hd =>
      obtain ⟨x, hx, h3, h4, -⟩ := h1 e he
      have := hp b x hb hx (hk.trans h3); subst this
      obtain ⟨rfl, h5⟩ := h4 hd
      exact .refl h5
    | @step e y he hh hy _ ih =>
      obtain ⟨x, hx, h3, -, h4, h5⟩ := h1 e he
      have := hp b x hb hx (hk.trans h3); subst this
      obtain ⟨z, hz, rfl, h6⟩ := h5 y hy
      exact .tail (ih hz rfl) h6 (h4 hh)
  · intro h
    clear hb
    induction h with
    | refl ho =>
      obtain ⟨e, he, h3, h4, -⟩ := h2 a ha ho
      exact h3 ▸ .drop he (h4 rfl)
    | @tail y c hy hn ho ih =>
      have hyL := hy.last_mem hL ha
      obtain ⟨e, he, h3, -, h4, h5⟩ := h2 c (hL y hyL c hn) ho
      exact h3 ▸ .step he h4 (h5 y hyL hn) ih

/-- Equations over successors: a number leaves a node from which a path leads to a node that drops it. -/
theorem leaves_backward {es : List Eqn} {i : Nat} {next : Id → List Id} {drop pass : Id → Bool} {L : Id → Prop}
    (hp : Rep.Inj L p) (hL : ∀ a, L a → ∀ b ∈ next a, L b) (hdp : ∀ x, L x → drop x = true → pass x = true)
    (h1 : ∀ e ∈ es, ∃ x, L x ∧ e.key = p x ∧ e.keep.testBit i = !drop x ∧ e.hold.testBit i = !pass x ∧ e.nbrs = (next x).map p)
    (h2 : ∀ x, L x → ∃ e ∈ es, e.key = p x) {a : Id} (ha : L a) :
    Leaves es i (p a) ↔ ∃ e, L e ∧ drop e = true ∧ PathIn next pass a e := by
  constructor
  · intro h
    generalize hk : p a = k at h
    induction h generalizing a with
    | @drop e he hd =>
      obtain ⟨x, hx, h3, h4, -⟩ := h1 e he
      have := hp a x ha hx (hk.trans h3); subst this
      rw [h4, Bool.not_eq_false'] at hd
      exact ⟨a, ha, hd, .refl (hdp a ha hd)⟩
    | @step e y he hh hy _ ih =>
      obtain ⟨x, hx, h3, -, h4, h5⟩ := h1 e he
      have := hp a x ha hx (hk.trans h3); subst this
      rw [h4, Bool.not_eq_false'] at hh
      rw [h5, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨e', h6, h7, h8⟩ := ih (hL a ha z hz) rfl
      exact ⟨e', h6, h7, h8.head hh hz⟩
  · rintro ⟨e, he, hd, h⟩
    have key : ∀ {x : Id}, L x → ∃ e ∈ es, e.key = p x ∧ e.keep.testBit i = !drop x ∧ e.hold.testBit i = !pass x ∧ e.nbrs = (next x).map p := by
      intro x hx
      obtain ⟨e, he, h3⟩ := h2 x hx
      obtain ⟨y, hy, h4, h5⟩ := h1 e he
      have := hp x y hx hy (h3.symm.trans h4); subst this
      exact ⟨e, he, h3, h5⟩
    have hlast : Leaves es i (p e) := by
      obtain ⟨q, hq, h3, h4, -⟩ := key he
      exact h3 ▸ .drop hq (by rw [h4, hd]; rfl)
    clear hd
    induction h with
    | refl => exact hlast
    | @tail b c hb hn ho ih =>
      have hbL := hb.last_mem hL ha
      refine ih hbL ?_
      obtain ⟨q, hq, h3, -, h4, h5⟩ := key hbL
      exact h3 ▸ .step hq (by rw [h4, hb.last_ok]; rfl) (by rw [h5]; exact List.mem_map_of_mem hn) hlast

/-! ## Members of the sets that the rules quantify over -/

namespace Rules

variable {d : DomRel}

theorem mem_R {a : Id} : a ∈ R g d ↔ a ∈ g.labels ∧ d.reach a = true := by simp [R]

theorem mem_loops {a : Id} : a ∈ loops g d ↔ a ∈ R g d ∧ ∃ c, g.contOf a = some c := by
  simp [loops, isLoop, Option.isSome_iff_exists]

theorem mem_headers {a : Id} : a ∈ headers g d ↔ a ∈ R g d ∧ ∃ m, g.mergeOf a = some m := by
  simp [headers, isHeader, Option.isSome_iff_exists]

theorem mem_switches {a : Id} : a ∈ switches g d ↔ a ∈ R g d ∧ isSwitch g a = true := by simp [switches]

theorem mem_cases {s t : Id} : t ∈ cases g s ↔ t ∈ g.succs s ∧ g.mergeOf s ≠ some t := by
  simp [cases, isMergeOf]

theorem mem_conts {c : Id} : c ∈ conts g d ↔ ∃ h ∈ loops g d, g.contOf h = some c := by simp [conts]

end Rules

/-- What dominates a reachable block is reachable. -/
theorem DomRel.Correct.reach_of_sdom {d : DomRel} (hd : d.Correct g) {a b : Id} (h : d.sdom a b = true) : d.reach a = true ∧ d.reach b = true ∧ a ∈ g.labels := by
  obtain ⟨h1, h2, h3⟩ := (hd.sdom a b).mp h
  refine ⟨(hd.reach a).mpr ?_, (hd.reach b).mpr h2, h1⟩
  clear h
  apply Classical.byContradiction
  intro hn
  apply h3
  unfold Reach at h2 hn
  clear h3
  have key : ∀ {c}, PathIn g.structSucc anyNode g.entry c → PathIn g.structSucc (except a) g.entry c := by
    intro c hp
    have hne : ∀ {x}, PathIn g.structSucc anyNode g.entry x → except a x = true := by
      intro x hx
      simp only [except, bne_iff_ne, ne_eq]
      rintro rfl; exact hn hx
    induction hp with
    | refl _ => exact .refl (hne (.refl rfl))
    | tail hp hn' _ ih => exact .tail ih hn' (hne (.tail hp hn' rfl))
  exact key h2

/-! ## The first tables -/

/-- The facts about `g`, from its labels. -/
def factsOf (g : Fn ι) (p : Id → Nat) : Facts := Facts.build g.blocks.length (p g.entry) (g.labels.map (nodeOf g p))

theorem make_eq (hn : g.labels.Nodup) : Facts.make g p = factsOf g p := by unfold Facts.make factsOf; rw [nodes_eq hn]

namespace Numbered

variable (H : Numbered g p)
include H

theorem lt' : ∀ a, a ∈ g.labels → p a < g.blocks.length + 1 := fun a ha => Nat.lt_succ_of_lt (H.lt a ha)

theorem preds_rep {b : Id} (hb : b ∈ g.labels) : Rep (· ∈ g.labels) p (at0 (factsOf g p).preds (p b)) fun a => b ∈ g.succs a :=
  (H.inverse_rep (r := g.succs) (fun _ h => h) (fun _ _ => rfl) (fun _ ha _ h => H.succ_mem ha h) hb).congr fun a ha => by simp [ha]

theorem mergeInv_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (factsOf g p).mergeInv (p b)) fun a => g.mergeOf a = some b :=
  (H.inverse_rep (r := fun a => (g.mergeOf a).toList) (fun _ h => h) (fun a _ => by simp only [nodeOf]; cases g.mergeOf a <;> rfl)
    (fun _ ha _ h => H.merge_mem ha (by simpa using h)) hb).congr fun a ha => by simp [ha]

theorem contInv_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (factsOf g p).contInv (p b)) fun a => g.contOf a = some b :=
  (H.inverse_rep (r := fun a => (g.contOf a).toList) (fun _ h => h) (fun a _ => by simp only [nodeOf]; cases g.contOf a <;> rfl)
    (fun _ ha _ h => H.cont_mem ha (by simpa using h)) hb).congr fun a ha => by simp [ha]

theorem structPreds_rep {b : Id} (hb : b ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (Facts.inverse (g.labels.map (nodeOf g p)) (·.structSucc)) (p b)) fun a => b ∈ g.structSucc a :=
  (H.inverse_rep (r := g.structSucc) (fun _ h => h) (fun a _ => structSucc_nodeOf a) (fun a ha b h => H.edges a ha b h) hb).congr
    fun a ha => by simp [ha]

theorem contOf_at {h c : Id} (hh : h ∈ g.labels) (hc : g.contOf h = some c) : at0 (factsOf g p).contOf (p h) = p c := by
  have := H.table_at (f := fun x => x.cont.getD g.blocks.length) hh
  simp only [nodeOf, hc, Option.map_some, Option.getD_some] at this
  exact this

theorem succ_at {a : Id} (ha : a ∈ g.labels) : (factsOf g p).succ.get? (p a) = some ((g.succs a).map p) := H.table_get (·.succ) ha

/-! ## Dominance -/

/-- What a block holds in the equations of dominance. -/
abbrev holdsAt (g : Fn ι) (p : Id → Nat) (x : Id) : Nat :=
  Facts.holds (g.blocks.length + 1) (factsOf g p).mergeInv (factsOf g p).contInv (p x)

theorem holds_rep {x : Id} (hx : x ∈ g.labels) : Rep (fun c : Nat × Id => c.2 ∈ g.labels) (inPart (g.blocks.length + 1) p)
    (holdsAt g p x) fun c => (c.1 = 0 ∧ c.2 = x ∨ c.1 = 1 ∧ g.mergeOf c.2 = some x) ∨ c.1 = 2 ∧ g.contOf c.2 = some x := by
  have h0 := Rep.shift (g.blocks.length + 1) 0 (Rep.bit (dom := (· ∈ g.labels)) (p := p) hx)
  have h1 := Rep.shift (g.blocks.length + 1) 1 (H.mergeInv_rep hx)
  rw [Nat.zero_mul, Nat.shiftLeft_zero] at h0
  rw [Nat.one_mul] at h1
  exact (h0.or h1).or (Rep.shift (g.blocks.length + 1) 2 (H.contInv_rep hx))

/-- A number stays in the solution for `b` when no path that avoids the blocks holding it leads to `b`. -/
theorem dom_spec {i : Nat} (hi : i < 3 * (g.blocks.length + 1)) {ok : Id → Bool}
    (hok : ∀ x ∈ g.labels, ok x = !(holdsAt g p x).testBit i) {b : Id} (hb : b ∈ g.labels) :
    (at0 (factsOf g p).dom (p b)).testBit i = true ↔ ¬ PathIn g.structSucc ok g.entry b := by
  let sp := Facts.inverse (g.labels.map (nodeOf g p)) (·.structSucc)
  let es := Facts.domEqns (g.blocks.length + 1) (p g.entry) (g.labels.map (nodeOf g p)) sp (factsOf g p).mergeInv (factsOf g p).contInv
  have hkeys : ∀ e ∈ es, ∃ x ∈ g.labels, e = ⟨p x, elems (at0 sp (p x)),
      if p x = p g.entry then holdsAt g p x else Facts.full (g.blocks.length + 1) 3, holdsAt g p x⟩ := by
    intro e he
    simp only [es, Facts.domEqns, List.map_map, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact ⟨x, hx, rfl⟩
  have hmem : ∀ x ∈ g.labels, ∃ e ∈ es, e.key = p x := by
    intro x hx
    simp only [es, Facts.domEqns, List.map_map]
    exact ⟨_, List.mem_map_of_mem hx, rfl⟩
  obtain ⟨e, he, hk⟩ := hmem b hb
  have hs := Solve.solve_spec (n := g.blocks.length) (w := 3 * (g.blocks.length + 1)) (fun e he => by
      obtain ⟨x, hx, rfl⟩ := hkeys e he; exact H.lt x hx) (fun e he y hy => by
      obtain ⟨x, hx, rfl⟩ := hkeys e he
      obtain ⟨z, hz, rfl, -⟩ := (H.structPreds_rep hx y).mp (mem_elems.mp hy)
      exact hmem z hz) he hi
  rw [hk] at hs
  refine hs.trans (not_congr (leaves_forward (L := (· ∈ g.labels)) H.inj H.edges H.entry_mem (fun e he => ?_) (fun x hx ho => ?_) hb))
  · obtain ⟨x, hx, rfl⟩ := hkeys e he
    refine ⟨x, hx, rfl, fun h => ?_, fun h => ?_, fun y hy => ?_⟩
    · dsimp only at h
      split at h
      · rename_i hx'; exact ⟨H.inj _ _ hx H.entry_mem hx', by rw [hok x hx, h]; rfl⟩
      · rw [Facts.full, testBit_below, decide_eq_false_iff_not] at h; exact absurd hi h
    · dsimp only at h
      rw [hok x hx, h]; rfl
    · obtain ⟨z, hz, rfl, h⟩ := (H.structPreds_rep hx y).mp (mem_elems.mp hy)
      exact ⟨z, hz, rfl, h⟩
  · obtain ⟨e, he, hk⟩ := hmem x hx
    obtain ⟨y, hy, rfl⟩ := hkeys e he
    obtain rfl := H.inj y x hy hx hk
    rw [hok y hx, Bool.not_eq_true'] at ho
    exact ⟨_, he, rfl, fun h => by dsimp only; rw [h, ite_eq_left rfl, ← h]; exact ho, ho,
      fun z hz h => mem_elems.mpr ((H.structPreds_rep hx _).mpr ⟨z, hz, rfl, h⟩)⟩

theorem dom_part {k : Nat} (hk : k < 3) {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) {ok : Id → Bool}
    (hok : ∀ x ∈ g.labels, ok x = false ↔ (k = 0 ∧ a = x ∨ k = 1 ∧ g.mergeOf a = some x) ∨ k = 2 ∧ g.contOf a = some x) :
    (at0 (factsOf g p).dom (p b)).testBit (k * (g.blocks.length + 1) + p a) = true ↔ ¬ PathIn g.structSucc ok g.entry b := by
  have h1 := H.lt' a ha
  refine H.dom_spec ?_ (fun x hx => ?_) hb
  · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · have h2 := (H.holds_rep hx).at_ (inPart_inj H.inj H.lt') (a := (k, a)) ha
    have h3 := (hok x hx).trans h2.symm
    change _ ↔ (holdsAt g p x).testBit (k * (g.blocks.length + 1) + p a) = true at h3
    cases h4 : ok x <;> cases h5 : (holdsAt g p x).testBit (k * (g.blocks.length + 1) + p a) <;> simp_all

/-- The blocks that dominate `b`; all blocks if `b` is unreachable. -/
theorem dom_rep {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) :
    (at0 (factsOf g p).dom (p b)).testBit (p a) = true ↔ ¬ PathIn g.structSucc (except a) g.entry b := by
  have := H.dom_part (k := 0) (by omega) ha hb (ok := except a) (fun x _ => by
    constructor
    · intro h; exact .inl (.inl ⟨rfl, (show x = a by simpa [except] using h).symm⟩)
    · rintro ((⟨-, rfl⟩ | ⟨h, -⟩) | ⟨h, -⟩)
      · simp [except]
      · cases h
      · cases h)
  rwa [Nat.zero_mul, Nat.zero_add] at this

theorem dom_reach {b : Id} (hb : b ∈ g.labels) :
    (at0 (factsOf g p).dom (p b)).testBit g.blocks.length = true ↔ ¬ Reach g b := by
  refine H.dom_spec (by omega) (fun x hx => ?_) hb
  have : ¬ (holdsAt g p x).testBit g.blocks.length = true := ?_
  · rw [Bool.not_eq_true] at this; rw [this]; rfl
  rw [H.holds_rep hx]
  rintro ⟨⟨k, a⟩, ha, h1, -⟩
  have h2 := H.lt a ha
  simp only [inPart] at h1
  cases k with
  | zero => omega
  | succ k => rw [Nat.succ_mul] at h1; omega

/-! ## Reachable blocks, loops, headers and cases -/

variable {d : DomRel} (hd : d.Correct g)
include hd

theorem reach_rep : Rep (· ∈ g.labels) p (factsOf g p).reach fun a => d.reach a = true :=
  (select_rep (f := fun x => !(at0 (factsOf g p).dom x.pos).testBit g.blocks.length)).congr fun a ha => by
    rw [hd.reach, Bool.not_eq_true', ← Bool.not_eq_true]
    exact (not_congr (H.dom_reach ha)).trans Classical.not_not

theorem R_rep : Rep (· ∈ g.labels) p (factsOf g p).reach (· ∈ Rules.R g d) :=
  (H.reach_rep hd).congr fun a ha => by simp [Rules.mem_R, ha]

theorem loops_rep : Rep (· ∈ g.labels) p (factsOf g p).loops (· ∈ Rules.loops g d) :=
  ((select_rep (f := (·.cont.isSome))).and (H.R_rep hd) H.inj).congr fun a ha => by
    simp [Rules.loops, Rules.isLoop, nodeOf, and_comm]

theorem headers_rep : Rep (· ∈ g.labels) p (factsOf g p).headers (· ∈ Rules.headers g d) :=
  ((select_rep (f := (·.merge.isSome))).and (H.R_rep hd) H.inj).congr fun a ha => by
    simp [Rules.headers, Rules.isHeader, nodeOf, and_comm]

theorem switches_rep : Rep (· ∈ g.labels) p (factsOf g p).switches (· ∈ Rules.switches g d) :=
  ((select_rep (f := (·.switch))).and (H.R_rep hd) H.inj).congr fun a ha => by
    simp [Rules.switches, nodeOf, and_comm]

theorem sels_rep : Rep (· ∈ g.labels) p (factsOf g p).sels fun a => a ∈ Rules.headers g d ∧ Rules.isSel g a = true :=
  ((H.headers_rep hd).diff (H.loops_rep hd) H.inj).congr fun a ha => by
    simp only [Rules.headers, Rules.loops, Rules.isSel, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1.2, h2 h1.1⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, fun _ => h2⟩

omit H hd in
theorem mem_labels {a : Id} (h : a ∈ Rules.R g d) : a ∈ g.labels := (Rules.mem_R.mp h).1

theorem conts_rep : Rep (· ∈ g.labels) p (factsOf g p).conts (· ∈ Rules.conts g d) := by
  refine (image_rep (r := fun h => (g.contOf h).getD 0) (H.loops_rep hd) fun h hh hl => ?_).congr fun c hc => ?_
  · obtain ⟨-, c, hc⟩ := Rules.mem_loops.mp hl
    exact ⟨by simpa [hc] using H.cont_mem hh hc, by simp only [hc, Option.getD_some]; exact H.contOf_at hh hc⟩
  · rw [Rules.mem_conts]
    constructor
    · rintro ⟨h, _, hl, rfl⟩
      obtain ⟨-, c, hc⟩ := Rules.mem_loops.mp hl
      exact ⟨h, hl, by simp [hc]⟩
    · rintro ⟨h, hl, hc⟩
      exact ⟨h, mem_labels (Rules.mem_loops.mp hl).1, hl, by simp [hc]⟩

omit hd in
theorem cases_nodeOf {s : Id} (hs : s ∈ g.labels) : (nodeOf g p s).cases = (Rules.cases g s).map p := by
  simp only [Node.cases, nodeOf, Rules.cases, Rules.isMergeOf, List.filter_map]
  congr 1
  refine List.filter_congr fun t ht => ?_
  simp only [Function.comp]
  cases hm : g.mergeOf s with
  | none => simp
  | some m =>
    have := H.eq_iff (H.merge_mem hs hm) (H.succ_mem hs ht)
    rw [Bool.eq_iff_iff]
    simp [this]

theorem owners_rep {t : Id} (ht : t ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (factsOf g p).owners (p t)) fun s => s ∈ Rules.switches g d ∧ t ∈ Rules.cases g s := by
  have he : (g.labels.map (nodeOf g p)).filter (fun x => (factsOf g p).switches.testBit x.pos) =
      (g.labels.filter fun a => (factsOf g p).switches.testBit (p a)).map (nodeOf g p) := by rw [List.filter_map]; rfl
  have := H.inverse_rep (f := (·.cases)) (r := Rules.cases g) (l := g.labels.filter fun a => (factsOf g p).switches.testBit (p a))
    (fun a h => (List.mem_filter.mp h).1) (fun a h => H.cases_nodeOf (List.mem_filter.mp h).1)
    (fun a h b hb => H.succ_mem (List.mem_filter.mp h).1 (Rules.mem_cases.mp hb).1) ht
  rw [← he] at this
  refine this.congr fun a ha => ?_
  rw [List.mem_filter, (H.switches_rep hd).at_ H.inj ha]
  simp [ha]

theorem cases_rep : Rep (· ∈ g.labels) p (factsOf g p).cases (· ∈ Rules.caseTargets g d) :=
  (select_rep (f := fun x => !none? (at0 (factsOf g p).owners x.pos))).congr fun t ht => by
    simp only [none?, nodeOf, Bool.not_eq_true', beq_eq_false_iff_ne, (H.owners_rep hd ht).ne_zero, Rules.caseTargets, List.mem_flatMap]
    constructor
    · rintro ⟨s, _, h1, h2⟩; exact ⟨s, h1, h2⟩
    · rintro ⟨s, h1, h2⟩; exact ⟨s, mem_labels (Rules.mem_switches.mp h1).1, h1, h2⟩

/-! ## Dominance as the rules read it -/

theorem sdom_iff {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) (hr : d.reach b = true) :
    d.sdom a b = true ↔ (at0 (factsOf g p).dom (p b)).testBit (p a) = true := by
  rw [hd.sdom, H.dom_rep ha hb, SDom]
  simp [ha, (hd.reach b).mp hr]

theorem sdom_eq {a b : Id} (ha : a ∈ g.labels) (hb : b ∈ g.labels) : (factsOf g p).sdom (p a) (p b) = d.sdom a b := by
  rw [Bool.eq_iff_iff, Facts.sdom, Bool.and_eq_true, (H.reach_rep hd).at_ H.inj hb]
  constructor
  · rintro ⟨h1, h2⟩; exact (H.sdom_iff hd ha hb h1).mpr h2
  · intro h
    have hr : d.reach b = true := (hd.reach b).mpr ((hd.sdom a b).mp h).2.1
    exact ⟨hr, (H.sdom_iff hd ha hb hr).mp h⟩

/-- One part of the solution for a reachable block, `a` being held by the blocks `held a`. -/
theorem part_rep {k : Nat} (hk : k < 3) {b : Id} (hb : b ∈ g.labels) (hr : d.reach b = true) (held : Id → Option Id)
    (hh : ∀ a ∈ g.labels, ∀ x ∈ g.labels, held a = some x ↔
      (k = 0 ∧ a = x ∨ k = 1 ∧ g.mergeOf a = some x) ∨ k = 2 ∧ g.contOf a = some x) (hl : ∀ a ∈ g.labels, ∀ x, held a = some x → x ∈ g.labels) :
    Rep (· ∈ g.labels) p (part (g.blocks.length + 1) k (at0 (factsOf g p).dom (p b))) fun a => ∃ x, held a = some x ∧ d.sdom x b = true := by
  intro i
  rw [testBit_part, Bool.and_eq_true, decide_eq_true_eq]
  have hlast : (at0 (factsOf g p).dom (p b)).testBit (k * (g.blocks.length + 1) + g.blocks.length) = false := by
    rw [← Bool.not_eq_true]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    refine fun h => (H.dom_spec (ok := anyNode) (by rcases this with rfl | rfl | rfl <;> omega) (fun x hx => ?_) hb).mp h ((hd.reach b).mp hr)
    have h1 : ¬ (holdsAt g p x).testBit (k * (g.blocks.length + 1) + g.blocks.length) = true := ?_
    · rw [Bool.not_eq_true] at h1; rw [h1]; rfl
    rw [H.holds_rep hx]
    rintro ⟨⟨j, a⟩, ha, h1, -⟩
    have h2 := H.lt a ha
    have h3 := (digits (Nat.lt_succ_of_lt h2) (Nat.lt_succ_self _) h1).2
    omega
  have key : ∀ a ∈ g.labels, (at0 (factsOf g p).dom (p b)).testBit (k * (g.blocks.length + 1) + p a) = true ↔ ∃ x, held a = some x ∧ d.sdom x b = true := by
    intro a ha
    rw [H.dom_part hk ha hb (ok := fun x => held a != some x) (fun x hx => by rw [← hh a ha x hx, bne_eq_false_iff_eq])]
    cases hx : held a with
    | none =>
      have h1 : (fun y : Id => (none : Option Id) != some y) = anyNode := by funext y; rfl
      rw [h1]
      exact iff_of_false (fun h => h ((hd.reach b).mp hr)) (by simp)
    | some x =>
      have h1 : (fun y => some x != some y) = except x := by
        funext y
        rw [Bool.eq_iff_iff, except, bne_iff_ne, bne_iff_ne]
        exact not_congr ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
      rw [h1]
      simp only [Option.some.injEq, exists_eq_left']
      rw [hd.sdom, SDom]
      simp [hl a ha x hx, (hd.reach b).mp hr]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i < g.blocks.length := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | h
      · exact h
      · rw [h, hlast] at h2; cases h2
    obtain ⟨a, ha, rfl⟩ := H.onto i hi
    exact ⟨a, ha, rfl, (key a ha).mp h2⟩
  · rintro ⟨a, ha, rfl, h⟩
    exact ⟨H.lt' a ha, (key a ha).mpr h⟩

theorem part0_rep {b : Id} (hb : b ∈ g.labels) (hr : d.reach b = true) :
    Rep (· ∈ g.labels) p (part (g.blocks.length + 1) 0 (at0 (factsOf g p).dom (p b))) fun a => d.sdom a b = true :=
  (H.part_rep hd (k := 0) (by omega) hb hr some (by simp) (fun a ha x h => by cases h; exact ha)).congr fun a _ => by simp

theorem part1_rep {b : Id} (hb : b ∈ g.labels) (hr : d.reach b = true) :
    Rep (· ∈ g.labels) p (part (g.blocks.length + 1) 1 (at0 (factsOf g p).dom (p b))) fun a => Rules.mergeDom g d a b = true :=
  (H.part_rep hd (k := 1) (by omega) hb hr g.mergeOf (by simp) (fun a ha x h => H.merge_mem ha h)).congr fun a _ => by
    unfold Rules.mergeDom; cases g.mergeOf a <;> simp

theorem part2_rep {b : Id} (hb : b ∈ g.labels) (hr : d.reach b = true) :
    Rep (· ∈ g.labels) p (part (g.blocks.length + 1) 2 (at0 (factsOf g p).dom (p b))) fun a => ∃ c, g.contOf a = some c ∧ d.sdom c b = true :=
  H.part_rep hd (k := 2) (by omega) hb hr g.contOf (by simp) (fun a ha x h => H.cont_mem ha h)

/-! ## Back edges and post-dominance -/

theorem mem_backs {h : Id} (hh : h ∈ g.labels) {i : Nat} :
    i ∈ (factsOf g p).backs (p h) ↔ ∃ a ∈ g.labels, p a = i ∧ a ∈ Rules.R g d ∧ Rules.backEdge g d a h = true := by
  have h1 := (H.preds_rep hh).and (H.R_rep hd) H.inj
  show i ∈ (elems (at0 (factsOf g p).preds (p h) &&& (factsOf g p).reach)).filter (fun e => (at0 (factsOf g p).dom e).testBit (p h)) ↔ _
  rw [List.mem_filter, mem_elems, h1 i]
  constructor
  · rintro ⟨⟨a, ha, rfl, h2, h3⟩, h4⟩
    refine ⟨a, ha, rfl, h3, ?_⟩
    rw [Rules.backEdge, Rules.isEdge, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨h2, (H.sdom_iff hd hh ha (Rules.mem_R.mp h3).2).mpr h4⟩
  · rintro ⟨a, ha, rfl, h3, h2⟩
    rw [Rules.backEdge, Rules.isEdge, Bool.and_eq_true, List.contains_iff_mem] at h2
    exact ⟨⟨a, ha, rfl, h2.1, h3⟩, (H.sdom_iff hd hh ha (Rules.mem_R.mp h3).2).mp h2.2⟩

/-- Every loop has back edges from one block only. -/
def OneBack (g : Fn ι) (p : Id → Nat) (d : DomRel) : Prop :=
  ∀ h ∈ Rules.loops g d, ∃ e ∈ g.labels, (factsOf g p).backs (p h) = [p e]

variable (h1 : OneBack g p d)
include h1

theorem back_unique {h : Id} (hh : h ∈ Rules.loops g d) : ∃ e ∈ Rules.R g d, (factsOf g p).backs (p h) = [p e] ∧
    ∀ a ∈ Rules.R g d, Rules.backEdge g d a h = true ↔ a = e := by
  obtain ⟨e, he, hb⟩ := h1 h hh
  have hL := mem_labels (Rules.mem_loops.mp hh).1
  have key : ∀ a ∈ g.labels, (a ∈ Rules.R g d ∧ Rules.backEdge g d a h = true) ↔ a = e := by
    intro a ha
    have h2 := H.mem_backs hd hL (i := p a)
    rw [hb, List.mem_singleton, H.eq_iff ha he] at h2
    rw [h2]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨a, ha, rfl, h3, h4⟩
    · rintro ⟨b, hb, h3, h4⟩; rwa [H.inj b a hb ha h3] at h4
  exact ⟨e, ((key e he).mpr rfl).1, hb, fun a ha => ⟨fun h => (key a (mem_labels ha)).mp ⟨ha, h⟩, fun h => ((key a (mem_labels ha)).mpr h).2⟩⟩

/-- The loops with a back edge from `x`. -/
def latchOf (g : Fn ι) (p : Id → Nat) : Trie Nat :=
  gather ((elems (factsOf g p).loops).filterMap fun h => ((factsOf g p).backs h).head?.map (·, bit h))

theorem latch_rep {x : Id} (hx : x ∈ g.labels) :
    Rep (· ∈ g.labels) p (at0 (latchOf g p) (p x)) fun h => h ∈ Rules.loops g d ∧ x ∈ Rules.R g d ∧ Rules.backEdge g d x h = true := by
  intro i
  simp only [latchOf, testBit_gather, at0_leaf, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filterMap, mem_elems, H.loops_rep hd _,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨h, hh, rfl, hl⟩, j, h2, rfl⟩, h3, h4⟩
    obtain ⟨e, he, h5, h6⟩ := H.back_unique hd h1 hl
    rw [h5, List.head?_cons, Option.some.injEq] at h2
    subst h2
    obtain rfl := H.inj e x (mem_labels he) hx h3
    exact ⟨h, hh, by simpa using h4, hl, he, (h6 e he).mpr rfl⟩
  · rintro ⟨h, hh, rfl, hl, hxR, hb⟩
    obtain ⟨e, he, h5, h6⟩ := H.back_unique hd h1 hl
    obtain rfl := (h6 x hxR).mp hb
    exact ⟨_, ⟨_, ⟨h, hh, rfl, hl⟩, p x, by rw [h5]; rfl, rfl⟩, rfl, by simp⟩

/-- One part of the solution of the equations of post-dominance. -/
theorem post_part {k : Nat} (hk : k < 2) {h e : Id} (hh : h ∈ Rules.loops g d) (he : e ∈ Rules.R g d)
    (hb : Rules.backEdge g d e h = true) {b : Id} (hbL : b ∈ g.labels) :
    (at0 (factsOf g p).post (p b)).testBit (k * (g.blocks.length + 1) + p h) = true ↔
      if k = 0 then ∀ x, g.isExit x = true → ¬ PathIn g.structSucc (except e) b x else ¬ PathIn g.structSucc anyNode b e := by
  have hhL := mem_labels (Rules.mem_loops.mp hh).1
  have hlt := H.lt' h hhL
  have heL := mem_labels he
  let es := Facts.postEqns (g.blocks.length + 1) (g.labels.map (nodeOf g p)) (latchOf g p)
  have hkeys : ∀ q ∈ es, ∃ x ∈ g.labels, q = ⟨p x, (g.structSucc x).map p,
      (if (g.succs x).isEmpty then at0 (latchOf g p) (p x) else below (g.blocks.length + 1)) |||
        diff (below (g.blocks.length + 1)) (at0 (latchOf g p) (p x)) <<< (g.blocks.length + 1), at0 (latchOf g p) (p x)⟩ := by
    intro q hq
    simp only [es, Facts.postEqns, List.mem_map, List.mem_reverse] at hq
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
    exact ⟨x, hx, by rw [structSucc_nodeOf]; simp [nodeOf]⟩
  have hmem : ∀ x ∈ g.labels, ∃ q ∈ es, q.key = p x := by
    intro x hx
    simp only [es, Facts.postEqns, List.mem_map, List.mem_reverse]
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hown : ∀ x ∈ g.labels, (at0 (latchOf g p) (p x)).testBit (p h) = decide (x = e) := by
    intro x hx
    rw [Bool.eq_iff_iff, (H.latch_rep hd h1 hx).at_ H.inj hhL, decide_eq_true_eq]
    obtain ⟨e', he', -, h6⟩ := H.back_unique hd h1 hh
    obtain rfl := (h6 e he).mp hb
    constructor
    · rintro ⟨-, h7, h8⟩; exact (h6 x h7).mp h8
    · rintro rfl; exact ⟨hh, he, hb⟩
  have hhigh : ∀ x ∈ g.labels, (at0 (latchOf g p) (p x)).testBit (g.blocks.length + 1 + p h) = false := by
    intro x hx
    rw [← Bool.not_eq_true, H.latch_rep hd h1 hx]
    rintro ⟨a, ha, h2, -⟩
    have := H.lt a ha; omega
  obtain ⟨q, hq, hqk⟩ := hmem b hbL
  have hs := fun hi => Solve.solve_spec (n := g.blocks.length) (w := 2 * (g.blocks.length + 1)) (i := k * (g.blocks.length + 1) + p h)
    (fun q hq => by obtain ⟨x, hx, rfl⟩ := hkeys q hq; exact H.lt x hx)
    (fun q hq y hy => by
      obtain ⟨x, hx, rfl⟩ := hkeys q hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hmem z (H.edges x hx z hz)) hq hi
  rw [hqk] at hs
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · refine (hs (by omega)).trans ?_
    rw [ite_eq_left rfl, Nat.zero_mul, Nat.zero_add]
    rw [leaves_backward (L := (· ∈ g.labels)) (next := g.structSucc) (drop := fun x => g.isExit x && except e x) (pass := except e) H.inj H.edges
      (fun x _ h => (Bool.and_eq_true .. ▸ h : _ ∧ _).2) (fun q hq => ?_) hmem hbL]
    · constructor
      · intro hn x hx hp
        have hxL := hp.last_mem (L := (· ∈ g.labels)) H.edges hbL
        exact hn ⟨x, hxL, by rw [hx, hp.last_ok]; rfl, hp⟩
      · rintro hn ⟨x, _, hx, hp⟩
        exact hn x (Bool.and_eq_true .. ▸ hx : _ ∧ _).1 hp
    · obtain ⟨x, hx, rfl⟩ := hkeys q hq
      refine ⟨x, hx, rfl, ?_, ?_, rfl⟩
      · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Fn.isExit, List.contains_iff_mem.mpr hx, Bool.true_and]
        rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
        cases (g.succs x).isEmpty with
        | true => simp only [ite_true, hown x hx, Bool.true_and, except]; by_cases hxe : x = e <;> simp [hxe]
        | false => simp [hlt]
      · dsimp only
        rw [hown x hx, except]; by_cases hxe : x = e <;> simp [hxe]
  · refine (hs (by omega)).trans ?_
    rw [ite_eq_right (by omega), Nat.one_mul]
    rw [leaves_backward (L := (· ∈ g.labels)) (next := g.structSucc) (drop := fun x => decide (x = e)) (pass := anyNode) H.inj H.edges
      (fun x _ h => rfl) (fun q hq => ?_) hmem hbL]
    · refine not_congr ⟨?_, fun h => ⟨e, heL, by simp, h⟩⟩
      rintro ⟨x, _, hx, hp⟩
      rw [decide_eq_true_eq] at hx
      exact hx ▸ hp
    · obtain ⟨x, hx, rfl⟩ := hkeys q hq
      refine ⟨x, hx, rfl, ?_, ?_, rfl⟩
      · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_diff, testBit_below]
        rw [decide_eq_true (show g.blocks.length + 1 + p h ≥ g.blocks.length + 1 by omega), Nat.add_sub_cancel_left, hown x hx, decide_eq_true hlt]
        have : (if (g.succs x).isEmpty = true then at0 (latchOf g p) (p x) else below (g.blocks.length + 1)).testBit (g.blocks.length + 1 + p h) = false := by
          split
          · exact hhigh x hx
          · simp
        rw [this]; simp
      · dsimp only
        rw [hhigh x hx]; rfl

/-- The back edge of the loop `h` comes from `e`, and `e` post-dominates `b`. -/
theorem spdom_eq {h e : Id} (hh : h ∈ Rules.loops g d) (he : e ∈ Rules.R g d) (hb : Rules.backEdge g d e h = true) {b : Id} (hbL : b ∈ g.labels) :
    (factsOf g p).spdom (p h) (p b) = d.spdom e b := by
  have h2 := H.post_part hd h1 (k := 0) (by omega) hh he hb hbL
  have h3 := H.post_part hd h1 (k := 1) (by omega) hh he hb hbL
  rw [Nat.zero_mul, Nat.zero_add, ite_eq_left rfl] at h2
  rw [Nat.one_mul, ite_eq_right (by omega)] at h3
  show ((at0 (factsOf g p).post (p b)).testBit (p h) && !(at0 (factsOf g p).post (p b)).testBit (g.blocks.length + 1 + p h)) = _
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h2, h3, hd.spdom, SPDom, Classical.not_not]
  exact ⟨fun ⟨h4, h5⟩ => ⟨hbL, mem_labels he, h5, h4⟩, fun ⟨_, _, h5, h4⟩ => ⟨h4, h5⟩⟩

end Numbered

#leanspv_verify_axioms Numbered.inverse_rep
#leanspv_verify_axioms innermost_rep

end LeanSpv.Cfg
