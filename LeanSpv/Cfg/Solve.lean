import LeanSpv.Core.Bits

/-!
# Greatest fixpoints of set equations on a graph (`LeanSpv.Cfg.Solve`)

Dominance, post-dominance, reachability and acyclicity are all of one form: which numbers `i` stay in the set of a node
`x`, when `i` leaves the set of `x` if `x` drops it, or if `x` does not hold it and it has left the set of a neighbour.
`solve` iterates over the nodes until no set changes, each set a number (`Core.Bits`). In the order of the blocks of a
module two or three rounds suffice; the fuel suffices always (`solve_spec`), because each round that changes something
makes a sum smaller.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Core.Bits

/-- The equation of the set of `key`: `keep ∩ (hold ∪ ⋂ sets of nbrs)`. -/
structure Eqn where
  key  : Nat
  nbrs : List Nat
  keep : Nat
  hold : Nat

/-- `i` leaves the set of the node. -/
inductive Leaves (es : List Eqn) (i : Nat) : Nat → Prop where
  | drop {e : Eqn} : e ∈ es → e.keep.testBit i = false → Leaves es i e.key
  | step {e : Eqn} {y : Nat} : e ∈ es → e.hold.testBit i = false → y ∈ e.nbrs → Leaves es i y → Leaves es i e.key

namespace Solve

/-- One round. The flag says whether a set changed. -/
def round (full : Nat) : List Eqn → Trie Nat → Bool → Trie Nat × Bool
  | [], t, changed => (t, changed)
  | e :: es, t, changed =>
    force (at0 t e.key) fun old =>
    force (old &&& (e.keep &&& (e.hold ||| andAll (at0 t) e.nbrs full))) fun new =>
    bif Nat.beq new old then round full es t changed else round full es (set t e.key new) true

def loop (full : Nat) (es : List Eqn) : Nat → Trie Nat → Trie Nat
  | 0, t => t
  | fuel + 1, t => match round full es t false with
    | (t', true) => loop full es fuel t'
    | (t', false) => t'

/-- The solution, for sets of numbers below `w` and keys below `n`. -/
def solve (n w : Nat) (es : List Eqn) : Trie Nat :=
  loop (below w) es (n * 2 ^ w + 1) (es.foldl (fun t e => set t e.key (below w)) .leaf)

/-- What gets smaller. -/
def size (t : Trie Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => size t n + at0 t n

theorem size_set (t : Trie Nat) (k v : Nat) : ∀ n, k < n → size (set t k v) n + at0 t k = size t n + v
  | 0, h => by omega
  | n + 1, h => by
    by_cases he : k = n
    · subst he
      have : ∀ m, m ≤ k → size (set t k v) m = size t m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih => intro hm; simp only [size]; rw [ih (by omega), at0_set, ite_eq_right (by omega)]
      simp only [size]
      rw [this k (Nat.le_refl k), at0_set, ite_eq_left rfl]; omega
    · have := size_set t k v n (by omega)
      simp only [size]
      rw [at0_set, ite_eq_right (fun h => he h.symm)]; omega

/-- Sets never lose a number that stays. -/
def Above (es : List Eqn) (w : Nat) (t : Trie Nat) : Prop :=
  ∀ e ∈ es, ∀ i < w, ¬ Leaves es i e.key → (at0 t e.key).testBit i = true

theorem round_spec {full : Nat} {all : List Eqn} {n w : Nat} (hfull : full = below w)
    (hn : ∀ e ∈ all, e.key < n) (hc : ∀ e ∈ all, ∀ y ∈ e.nbrs, ∃ e' ∈ all, e'.key = y) :
    ∀ (es : List Eqn) (t : Trie Nat) (b : Bool), (∀ e ∈ es, e ∈ all) → Above all w t →
      Above all w (round full es t b).1 ∧ size (round full es t b).1 n ≤ size t n ∧
      ((round full es t b).2 = true → b = true ∨ size (round full es t b).1 n < size t n) ∧
      ((round full es t b).2 = false → b = false ∧ (round full es t b).1 = t ∧ ∀ e ∈ es,
        at0 t e.key &&& (e.keep &&& (e.hold ||| andAll (at0 t) e.nbrs full)) = at0 t e.key)
  | [], t, b, _, ha => by simp only [round]; exact ⟨ha, Nat.le_refl _, .inl, fun h => ⟨h, trivial, by simp⟩⟩
  | e :: es, t, b, hs, ha => by
    simp only [round, force_eq, cond_eq_ite, Nat.beq_eq]
    have he : e ∈ all := hs e (by simp)
    split
    · rename_i h
      obtain ⟨h1, h2, h3, h4⟩ := round_spec hfull hn hc es t b (fun e he => hs e (by simp [he])) ha
      refine ⟨h1, h2, h3, fun hf => ?_⟩
      obtain ⟨h5, h6, h7⟩ := h4 hf
      exact ⟨h5, h6, by simpa using ⟨h, h7⟩⟩
    · rename_i h
      generalize hv : at0 t e.key &&& (e.keep &&& (e.hold ||| andAll (at0 t) e.nbrs full)) = v at h ⊢
      have hlt : v < at0 t e.key := by
        have : v ≤ at0 t e.key := hv ▸ Nat.and_le_left
        omega
      have ha' : Above all w (set t e.key v) := by
        intro e' he' i hi hl
        rw [at0_set]
        split
        · rename_i hk
          rw [hk] at hl
          rw [← hv]
          simp only [Nat.testBit_and, Nat.testBit_or, testBit_andAll, hfull, testBit_below, Bool.and_eq_true, Bool.or_eq_true,
            List.all_eq_true, decide_eq_true_eq]
          refine ⟨ha e he i hi hl, ?_, ?_⟩
          · cases hk : e.keep.testBit i with
            | true => rfl
            | false => exact absurd (.drop he hk) hl
          · cases hh : e.hold.testBit i with
            | true => exact .inl rfl
            | false =>
              refine .inr ⟨hi, fun y hy => ?_⟩
              obtain ⟨e'', h1, rfl⟩ := hc e he y hy
              exact ha e'' h1 i hi fun h2 => hl (.step he hh hy h2)
        · exact ha e' he' i hi hl
      have hsz := size_set t e.key v n (hn e he)
      obtain ⟨h1, h2, h3, h4⟩ := round_spec hfull hn hc es (set t e.key v) true (fun e he => hs e (by simp [he])) ha'
      exact ⟨h1, by omega, fun _ => .inr (by omega), fun hf => absurd (h4 hf).1 (by simp)⟩

theorem loop_spec {full : Nat} {es : List Eqn} {n w : Nat} (hfull : full = below w)
    (hn : ∀ e ∈ es, e.key < n) (hc : ∀ e ∈ es, ∀ y ∈ e.nbrs, ∃ e' ∈ es, e'.key = y) :
    ∀ (fuel : Nat) (t : Trie Nat), size t n < fuel → Above es w t →
      Above es w (loop full es fuel t) ∧ ∀ e ∈ es,
        at0 (loop full es fuel t) e.key &&& (e.keep &&& (e.hold ||| andAll (at0 (loop full es fuel t)) e.nbrs full)) =
          at0 (loop full es fuel t) e.key
  | 0, _, h, _ => by omega
  | fuel + 1, t, h, ha => by
    obtain ⟨h1, h2, h3, h4⟩ := round_spec hfull hn hc es t false (fun _ h => h) ha
    unfold loop
    generalize hr : round full es t false = r at h1 h2 h3 h4 ⊢
    obtain ⟨t', b⟩ := r
    cases b with
    | true =>
      have := (h3 rfl).resolve_left (by simp)
      exact loop_spec hfull hn hc fuel t' (by simp only at this; omega) h1
    | false =>
      obtain ⟨-, rfl, h5⟩ := h4 rfl
      exact ⟨h1, h5⟩

/-- **The solution is right**: a number is in the set of a node if and only if it does not leave it. -/
theorem solve_spec {n w : Nat} {es : List Eqn} (hn : ∀ e ∈ es, e.key < n)
    (hc : ∀ e ∈ es, ∀ y ∈ e.nbrs, ∃ e' ∈ es, e'.key = y) {e : Eqn} (he : e ∈ es) {i : Nat} (hi : i < w) :
    (at0 (solve n w es) e.key).testBit i = true ↔ ¬ Leaves es i e.key := by
  have h0 : ∀ (l : List Eqn) (t : Trie Nat), (∀ k, at0 t k ≤ below w) → (∀ k, at0 (l.foldl (fun t e => set t e.key (below w)) t) k ≤ below w) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons e l ih =>
      intro t h
      refine ih _ fun k => ?_
      rw [at0_set]; split
      · exact Nat.le_refl _
      · exact h k
  have h1 : ∀ (l : List Eqn) (t : Trie Nat) (k : Nat), ((∃ e ∈ l, e.key = k) ∨ at0 t k = below w) →
      at0 (l.foldl (fun t e => set t e.key (below w)) t) k = below w := by
    intro l
    induction l with
    | nil => intro t k h; simpa using h
    | cons e l ih =>
      intro t k h
      refine ih _ k ?_
      rw [at0_set]
      by_cases hk : k = e.key
      · exact .inr (by rw [ite_eq_left hk])
      · rw [ite_eq_right hk]
        rcases h with ⟨e', h2, h3⟩ | h
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact absurd h3.symm hk
          · exact .inl ⟨e', h2, h3⟩
        · exact .inr h
  have hsize : ∀ (t : Trie Nat), (∀ k, at0 t k ≤ below w) → ∀ m, size t m ≤ m * 2 ^ w := by
    intro t h m
    induction m with
    | zero => simp [size]
    | succ m ih =>
      have := h m
      simp only [size, Nat.succ_mul]
      have := Nat.two_pow_pos w
      simp only [below] at *
      omega
  obtain ⟨h2, h3⟩ := loop_spec (full := below w) rfl hn hc (n * 2 ^ w + 1)
    (es.foldl (fun t e => set t e.key (below w)) .leaf)
    (Nat.lt_succ_of_le (hsize _ (h0 _ _ fun k => by simp) n))
    (fun e he i hi _ => by rw [h1 es _ _ (.inl ⟨e, he, rfl⟩), testBit_below, decide_eq_true hi])
  change Above es w (solve n w es) at h2
  change ∀ e ∈ es, at0 (solve n w es) e.key &&& (e.keep &&& (e.hold ||| andAll (at0 (solve n w es)) e.nbrs (below w))) =
    at0 (solve n w es) e.key at h3
  refine ⟨fun h hl => ?_, h2 e he i hi⟩
  have : ∀ k, Leaves es i k → (at0 (solve n w es) k).testBit i = false := by
    intro k hk
    induction hk with
    | @drop e he hd =>
      rw [← h3 e he]
      simp [hd]
    | @step e y he hh hy _ ih =>
      rw [← h3 e he]
      simp only [Nat.testBit_and, Nat.testBit_or, testBit_andAll, hh, Bool.false_or]
      have : (e.nbrs.all fun x => (at0 (solve n w es) x).testBit i) = false := by
        rw [← Bool.not_eq_true, List.all_eq_true]
        intro h; rw [h y hy] at ih; cases ih
      simp [this]
  rw [this _ hl] at h; cases h

#leanspv_verify_axioms solve_spec

end Solve

end LeanSpv.Cfg
