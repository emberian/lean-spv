import LeanSpv.Verify.Epochs
import LeanSpv.Vulkan.Timed

/-!
# Logs of a dispatch that make consistent executions (`LeanSpv.Verify.TimedLog`)

A `Log` gives each event of each invocation a time, such that every byte read is the latest one written. It grows by one
instant at a time (`Log.step`): the new reads take their bytes from the log, and the new writes become the latest.
`Log.consistent` turns the log of a whole dispatch into an execution of the Vulkan memory model: the host writes before
all of it and reads the final bytes after all of it.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec LeanSpv.Vulkan

variable {D : Dispatch}

/-! ## Values as bytes -/

/-- The number with the bytes `f 0`, …, `f (n - 1)`, least significant first. -/
def natOf : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 256 * natOf n fun k => f (k + 1)

theorem natOf_lt {f : Nat → Nat} (hf : ∀ k, f k < 256) : ∀ n, natOf n f < 2 ^ (8 * n)
  | 0 => by simp [natOf]
  | n + 1 => by
    have h1 := natOf_lt (f := fun k => f (k + 1)) (fun k => hf _) n
    have h2 := hf 0
    rw [natOf, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    omega

theorem natOf_byte {f : Nat → Nat} (hf : ∀ k, f k < 256) : ∀ (n k : Nat), k < n → (natOf n f >>> (8 * k)) % 256 = f k
  | n + 1, 0, _ => by have := hf 0; simp only [natOf, Nat.mul_zero, Nat.shiftRight_zero]; omega
  | n + 1, k + 1, h => by
    have := natOf_byte (f := fun k => f (k + 1)) (fun k => hf _) n k (by omega)
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.shiftRight_add]
    have h0 := hf 0
    rw [show natOf (n + 1) f >>> 8 = natOf n fun k => f (k + 1) by
      rw [Nat.shiftRight_eq_div_pow, natOf]; omega]
    exact this

/-- A value of `n ≤ 8` bytes. -/
def valOf (n : Nat) (f : Nat → Nat) : UInt64 := .ofNat (natOf n f)

theorem valOf_toNat {f : Nat → Nat} (hf : ∀ k, f k < 256) {n : Nat} (hn : n ≤ 8) : (valOf n f).toNat = natOf n f := by
  have h1 := natOf_lt hf n
  have h2 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [valOf, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem valOf_byte {f : Nat → Nat} (hf : ∀ k, f k < 256) {n k : Nat} (hn : n ≤ 8) (hk : k < n) :
    byteOf (valOf n f) k = f k := by
  rw [byteOf, valOf_toNat hf hn, natOf_byte hf n k hk]

theorem byteOf_lt (v : UInt64) (k : Nat) : byteOf v k < 256 := Nat.mod_lt _ (by decide)

/-! ## Logs -/

/-- Byte `k` after location `l`, as invocation `a` sees it. -/
def cellAt (a : Inv D) (l : MemLoc) (k : Nat) : Cell :=
  ⟨.of l.storageClass a.tid, .bound l.storageClass l.binding, l.byteAddr + k⟩

/-- Event `q` of invocation `b` writes `β` to the byte `c`. -/
def Writes (evs : Inv D → List LaneEvent) (b : Inv D) (q : Nat) (c : Cell) (β : Nat) : Prop :=
  ∃ f l w v k, (evs b)[q]? = some f ∧ writeOf f.kind = some (l, w, v) ∧ k < w ∧ c = cellAt b l k ∧ β = byteOf v k

/-- At time `τ` the byte `c` is `β`: what the latest write before `τ` left there, or its first value `z c`. -/
def Latest (z : Cell → Nat) (evs : Inv D → List LaneEvent) (T : Inv D → Nat → Nat) (c : Cell) (τ β : Nat) : Prop :=
  (β = z c ∧ ∀ b q γ, Writes evs b q c γ → τ < T b q) ∨
    ∃ b q, Writes evs b q c β ∧ T b q < τ ∧ ∀ b' q' γ, Writes evs b' q' c γ → T b' q' ≤ T b q ∨ τ < T b' q'

/-- The events `evs a` of each invocation, event `p` at time `T a p`, all before `now`. -/
structure Log (z : Cell → Nat) (evs : Inv D → List LaneEvent) (T : Inv D → Nat → Nat) (now : Nat) : Prop where
  mono : ∀ a p q, p < q → q < (evs a).length → T a p < T a q
  lt   : ∀ a p, p < (evs a).length → T a p < now
  /-- The invocations of a workgroup execute its `k`-th barrier at the same time. -/
  bar  : ∀ a b p q e f, a.w = b.w → (evs a)[p]? = some e → (evs b)[q]? = some f → isWgBarrier e.kind = true →
    isWgBarrier f.kind = true → epochOf (evs a) p = epochOf (evs b) q → T a p = T b q ∧ e = f
  read : ∀ a p e l w v k, (evs a)[p]? = some e → readOf e.kind = some (l, w, v) → k < w →
    Latest z evs T (cellAt a l k) (T a p) (byteOf v k)
  cur  : ∀ c, ∃ β, Latest z evs T c now β

theorem Log.empty (z : Cell → Nat) : Log (D := D) z (fun _ => []) (fun _ _ => 0) 0 :=
  ⟨fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ _ _ _ _ _ h => by simp at h,
    fun _ _ _ _ _ _ _ h => by simp at h, fun c => ⟨z c, .inl ⟨rfl, fun _ _ _ ⟨_, _, _, _, _, h, _⟩ => by simp at h⟩⟩⟩

theorem Latest.lt {z : Cell → Nat} {evs : Inv D → List LaneEvent} {T : Inv D → Nat → Nat} {c : Cell} {τ β : Nat}
    (hz : ∀ c, z c < 256) (h : Latest z evs T c τ β) : β < 256 := by
  rcases h with ⟨rfl, -⟩ | ⟨b, q, ⟨_, _, _, _, _, -, -, -, -, rfl⟩, -⟩
  · exact hz c
  · exact byteOf_lt _ _

section
variable {evs new : Inv D → List LaneEvent}

theorem at_append (one : ∀ a, (new a).length ≤ 1) {a : Inv D} {p : Nat} {e : LaneEvent}
    (h : (evs a ++ new a)[p]? = some e) : (p < (evs a).length ∧ (evs a)[p]? = some e) ∨
      (p = (evs a).length ∧ new a = [e]) := by
  rcases Nat.lt_or_ge p (evs a).length with hp | hp
  · rw [List.getElem?_append_left hp] at h; exact .inl ⟨hp, h⟩
  · rw [List.getElem?_append_right hp] at h
    have h1 := (List.getElem?_eq_some_iff.mp h).1
    have h2 := one a
    have h0 : p - (evs a).length = 0 := by omega
    rw [h0] at h
    refine .inr ⟨by omega, ?_⟩
    cases hn : new a with
    | nil => rw [hn] at h; cases h
    | cons x l =>
      rw [hn] at h h2
      simp only [List.length_cons] at h2
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simpa using h

theorem Writes.old {b : Inv D} {q : Nat} {c : Cell} {β : Nat} (h : Writes evs b q c β) :
    q < (evs b).length ∧ Writes (fun a => evs a ++ new a) b q c β := by
  obtain ⟨f, l, w, v, k, h1, h2⟩ := h
  have hq := (List.getElem?_eq_some_iff.mp h1).1
  exact ⟨hq, f, l, w, v, k, by rw [List.getElem?_append_left hq]; exact h1, h2⟩

theorem Writes.cases (one : ∀ a, (new a).length ≤ 1) {b : Inv D} {q : Nat} {c : Cell} {β : Nat}
    (h : Writes (fun a => evs a ++ new a) b q c β) : (q < (evs b).length ∧ Writes evs b q c β) ∨
      (q = (evs b).length ∧ ∃ f, new b = [f] ∧ writeOf f.kind ≠ none) := by
  obtain ⟨f, l, w, v, k, h1, h2⟩ := h
  rcases at_append one h1 with ⟨hq, h1⟩ | ⟨hq, h1⟩
  · exact .inl ⟨hq, f, l, w, v, k, h1, h2⟩
  · exact .inr ⟨hq, f, h1, by rw [h2.1]; simp⟩

theorem epochOf_append_lt {l m : List LaneEvent} {p : Nat} (h : p ≤ l.length) : epochOf (l ++ m) p = epochOf l p := by
  unfold epochOf; rw [List.take_append_of_le_length h]

theorem epochOf_lt_count {l : List LaneEvent} {p : Nat} {e : LaneEvent} (h : l[p]? = some e) (hw : isWgBarrier e.kind = true) :
    epochOf l p < l.countP fun e => isWgBarrier e.kind := by
  obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp h
  have h1 : l = l.take p ++ l[p] :: l.drop (p + 1) := by simp
  unfold epochOf
  conv => rhs; rw [h1]
  rw [List.countP_append, List.countP_cons_of_pos (by rw [he]; exact hw)]
  omega

/-- The times `T`, with `now` for the events after `evs`. -/
def stamp (evs : Inv D → List LaneEvent) (T : Inv D → Nat → Nat) (now : Nat) (a : Inv D) (p : Nat) : Nat :=
  if p < (evs a).length then T a p else now

/-- **One more instant.** At time `now` each invocation makes at most one event more. -/
theorem Log.step {z : Cell → Nat} {T : Inv D → Nat → Nat} {now : Nat} (h : Log z evs T now) {β : Cell → Nat}
    (hβ : ∀ c, Latest z evs T c now (β c)) (one : ∀ a, (new a).length ≤ 1)
    (apart : ∀ a b, ∀ e ∈ new a, ∀ f ∈ new b, readOf e.kind ≠ none → writeOf f.kind = none)
    (reads : ∀ a, ∀ e ∈ new a, ∀ l w v k, readOf e.kind = some (l, w, v) → k < w → byteOf v k = β (cellAt a l k))
    (bars : ∀ a, ∀ e ∈ new a, isWgBarrier e.kind = true → ∀ b : Inv D, a.w = b.w → new b = [e])
    (count : ∀ a b : Inv D, a.w = b.w →
      (evs a).countP (fun e => isWgBarrier e.kind) = (evs b).countP fun e => isWgBarrier e.kind) :
    Log z (fun a => evs a ++ new a) (stamp evs T now) (now + 1) := by
  have T_old : ∀ {a p}, p < (evs a).length → stamp evs T now a p = T a p := fun h => ite_eq_left h
  have T_new : ∀ {a : Inv D} {p}, p = (evs a).length → stamp evs T now a p = now := fun h => ite_eq_right (by omega)
  have le : ∀ a p, stamp evs T now a p ≤ now := by
    intro a p
    unfold stamp
    split
    · rename_i hp; exact Nat.le_of_lt (h.lt a p hp)
    · exact Nat.le_refl _
  -- what was so before `now` is still so
  have keep : ∀ {c τ γ}, τ < now → Latest z evs T c τ γ →
      Latest z (fun a => evs a ++ new a) (stamp evs T now) c τ γ := by
    intro c τ γ hτ hl
    rcases hl with ⟨h1, h2⟩ | ⟨b, q, h1, h2, h3⟩
    · refine .inl ⟨h1, fun b q γ hw => ?_⟩
      rcases hw.cases one with ⟨hq, hw⟩ | ⟨hq, -⟩
      · rw [T_old hq]; exact h2 b q γ hw
      · rw [T_new hq]; exact hτ
    · obtain ⟨hq, h1'⟩ := h1.old (new := new)
      refine .inr ⟨b, q, h1', by rw [T_old hq]; exact h2, fun b' q' γ hw => ?_⟩
      rcases hw.cases one with ⟨hq', hw⟩ | ⟨hq', -⟩
      · rw [T_old hq, T_old hq']; exact h3 b' q' γ hw
      · rw [T_new hq']; exact .inr hτ
  -- and so is what is so now, if nobody writes
  have stay : ∀ {c γ τ}, now ≤ τ → (∀ b q γ, Writes (fun a => evs a ++ new a) b q c γ → q < (evs b).length) →
      Latest z evs T c now γ →
      Latest z (fun a => evs a ++ new a) (stamp evs T now) c τ γ := by
    intro c γ τ hτ hold hl
    have old : ∀ {b q γ}, Writes (fun a => evs a ++ new a) b q c γ → Writes evs b q c γ ∧ q < (evs b).length := by
      intro b q γ hw
      have hq := hold b q γ hw
      rcases hw.cases one with ⟨-, hw⟩ | ⟨hq', -⟩
      · exact ⟨hw, hq⟩
      · omega
    rcases hl with ⟨h1, h2⟩ | ⟨b, q, h1, h2, h3⟩
    · refine .inl ⟨h1, fun b q γ hw => ?_⟩
      obtain ⟨hw, hq⟩ := old hw
      have := h2 b q γ hw; have := h.lt b q hq; omega
    · obtain ⟨hq, h1'⟩ := h1.old (new := new)
      refine .inr ⟨b, q, h1', by rw [T_old hq]; omega, fun b' q' γ hw => ?_⟩
      obtain ⟨hw, hq'⟩ := old hw
      rw [T_old hq, T_old hq']
      have := h.lt b' q' hq'
      exact (h3 b' q' γ hw).imp_right fun h => by omega
  refine ⟨fun a p q hpq hq => ?_, fun a p _ => Nat.lt_succ_of_le (le a p), ?_, ?_, fun c => ?_⟩
  · have h1 := one a
    simp only [List.length_append] at hq
    rw [T_old (show p < (evs a).length by omega)]
    rcases Nat.lt_or_ge q (evs a).length with hq' | hq'
    · rw [T_old hq']; exact h.mono a p q hpq hq'
    · rw [T_new (by omega)]; exact h.lt a p (by omega)
  · intro a b p q e f hab hp hq he hf hn
    rcases at_append one hp with ⟨hp', hp⟩ | ⟨hp', hp⟩ <;> rcases at_append one hq with ⟨hq', hq⟩ | ⟨hq', hq⟩
    · rw [epochOf_append_lt (Nat.le_of_lt hp'), epochOf_append_lt (Nat.le_of_lt hq')] at hn
      rw [T_old hp', T_old hq']
      exact h.bar a b p q e f hab hp hq he hf hn
    · exfalso
      rw [epochOf_append_lt (Nat.le_of_lt hp'), epochOf_append_lt (Nat.le_of_eq hq')] at hn
      have h1 := epochOf_lt_count hp he
      have h2 := count a b hab
      rw [hn, hq', epochOf, List.take_length] at h1; omega
    · exfalso
      rw [epochOf_append_lt (Nat.le_of_eq hp'), epochOf_append_lt (Nat.le_of_lt hq')] at hn
      have h1 := epochOf_lt_count hq hf
      have h2 := count a b hab
      rw [← hn, hp', epochOf, List.take_length] at h1; omega
    · rw [T_new hp', T_new hq']
      have := bars a e (by rw [hp]; simp) he b hab
      rw [hq] at this
      exact ⟨rfl, (List.cons.inj this).1.symm⟩
  · intro a p e l w v k hp hr hk
    rcases at_append one hp with ⟨hp', hp⟩ | ⟨hp', hp⟩
    · simp only [T_old hp']
      exact keep (h.lt a p hp') (h.read a p e l w v k hp hr hk)
    · simp only [T_new hp']
      have hm : e ∈ new a := by rw [hp]; simp
      rw [reads a e hm l w v k hr hk]
      refine stay (Nat.le_refl _) (fun b q γ hw => ?_) (hβ _)
      rcases hw.cases one with ⟨hq, -⟩ | ⟨-, f, hf, hw⟩
      · exact hq
      · exact absurd (apart a b e hm f (by rw [hf]; simp) (by rw [hr]; simp)) hw
  · by_cases hx : ∃ b γ, Writes (fun a => evs a ++ new a) b (evs b).length c γ
    · obtain ⟨b, γ, hw⟩ := hx
      exact ⟨γ, .inr ⟨b, _, hw, by rw [T_new rfl]; omega, fun b' q' γ' _ => by rw [T_new rfl]; exact .inl (le b' q')⟩⟩
    · refine ⟨β c, stay (Nat.le_succ _) (fun b q γ hw => ?_) (hβ c)⟩
      rcases hw.cases one with ⟨hq, -⟩ | ⟨hq, -⟩
      · exact hq
      · exact absurd ⟨b, γ, hq ▸ hw⟩ hx

end

/-! ## The host -/

/-- What initial memory holds: the push constants and other inputs of each invocation, and 0 elsewhere. -/
noncomputable def startByte (D : Dispatch) (c : Cell) : Nat :=
  open Classical in
  if h : ∃ β b i t, ∃ v : BitVec 8, b ∈ D.mem ∧ b.sc.isInvocationPrivate = true ∧ b.bytes[i]? = some (some v) ∧
      c = ⟨.invocation t, .bound b.sc b.binding, i⟩ ∧ β = v.toNat
  then h.choose else 0

theorem startByte_lt (D : Dispatch) (c : Cell) : startByte D c < 256 := by
  unfold startByte
  split
  · rename_i h
    obtain ⟨_, _, _, v, -, -, -, -, hb⟩ := h.choose_spec
    rw [hb]; exact v.isLt
  · decide

theorem startByte_eq (hd : Distinct D) {b : Buffer} (hb : b ∈ D.mem) (hp : b.sc.isInvocationPrivate = true) {i : Nat} {v : BitVec 8}
    (hv : b.bytes[i]? = some (some v)) (t : ThreadId) : startByte D ⟨.invocation t, .bound b.sc b.binding, i⟩ = v.toNat := by
  have hex : ∃ β b' i' t', ∃ v' : BitVec 8, b' ∈ D.mem ∧ b'.sc.isInvocationPrivate = true ∧ b'.bytes[i']? = some (some v') ∧
      (⟨.invocation t, .bound b.sc b.binding, i⟩ : Cell) = ⟨.invocation t', .bound b'.sc b'.binding, i'⟩ ∧ β = v'.toNat :=
    ⟨_, b, i, t, v, hb, hp, hv, rfl, rfl⟩
  unfold startByte
  rw [dite_eq_left hex]
  obtain ⟨b', i', t', v', h1, -, h2, h3, h4⟩ := hex.choose_spec
  simp only [Cell.mk.injEq, ObjId.bound.injEq] at h3
  obtain ⟨-, ⟨h5, h6⟩, rfl⟩ := h3
  obtain rfl : b = b' := eq_of_key hd hb h1 (by rw [h5, h6])
  rw [hv] at h2
  cases h2; exact h4
where
  eq_of_key {f : Buffer → StorageClass × Nat} {l : List Buffer} (h : (l.map f).Nodup) {a b : Buffer} (ha : a ∈ l) (hb : b ∈ l)
      (he : f a = f b) : a = b := by
    induction l with
    | nil => cases ha
    | cons x l ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
      rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
      · rw [h1, h2]
      · exact absurd (h1 ▸ he).symm (h.1 b h2)
      · exact absurd (h2 ▸ he) (h.1 a h1)
      · exact ih h.2 h1 h2

/-- The first value of a byte: what the host wrote there, or what initial memory holds. -/
noncomputable def hostByte (D : Dispatch) (c : Cell) : Nat :=
  open Classical in
  if h : ∃ β l w u k, (l, w, some u) ∈ D.cells ∧ k < w ∧
      c = ⟨.of l.storageClass D.host, .bound l.storageClass l.binding, l.byteAddr + k⟩ ∧ β = byteOf u k
  then h.choose else startByte D c

theorem hostByte_lt (D : Dispatch) (c : Cell) : hostByte D c < 256 := by
  unfold hostByte
  split
  · rename_i h
    obtain ⟨_, _, _, _, -, -, -, hb⟩ := h.choose_spec
    rw [hb]; exact byteOf_lt _ _
  · exact startByte_lt D c

/-- What the host reads after a log whose bytes are `β`. -/
def hostOut (D : Dispatch) (β : Cell → Nat) (l : MemLoc) : UInt64 :=
  valOf (D.hostTy l.binding).bytes fun k => β ⟨.of l.storageClass D.host, .bound l.storageClass l.binding, l.byteAddr + k⟩

/-- An event of an invocation that the memory model can accept: well-formed, no atomic access, and no control barrier but
those of the workgroup. -/
def Legal (e : LaneEvent) : Prop :=
  let m : MemEvent := ⟨0, default, 0, e.kind, e.scope, e.sem, e.isPriv⟩
  semanticsOk m = true ∧ accessOk m = true ∧ m.isA = false ∧ (m.isCBAR = true → isWgBarrier e.kind = true)

/-- Every buffer is a descriptor or shared memory that shaders may write, in a storage class that memory semantics know,
or an input of the invocations that they may not write, such as push constants. -/
def sharedOrInput (m : Mem) : Bool := m.all fun b =>
  if b.sc.isInvocationPrivate then b.readOnly else !b.readOnly && (SemClass.ofStorage? b.sc).isSome


theorem ofLeBytes_lt : ∀ (bs : List (BitVec 8)), bs.length ≤ 8 → (ofLeBytes bs).toNat < 2 ^ (8 * bs.length)
  | [], _ => by simp [ofLeBytes]
  | b :: bs, h => by
    simp only [List.length_cons] at h ⊢
    have ih := ofLeBytes_lt bs (by omega)
    have hb := b.isLt
    rw [ofLeBytes, BitVec.toNat_or]
    have h8 : 2 ^ (8 * (bs.length + 1)) = 2 ^ (8 * bs.length) * 256 := by rw [show 8 * (bs.length + 1) = 8 * bs.length + 8 by omega, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ (8 * bs.length) := Nat.one_le_two_pow
    refine Nat.or_lt_two_pow ?_ ?_
    · rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem initialized_length : ∀ {l : List (Option (BitVec 8))} {bs : List (BitVec 8)}, initialized l = some bs →
    bs.length = l.length
  | [], _, h => by cases h; rfl
  | none :: _, _, h => by cases h
  | some b :: l, bs, h => by
    simp only [initialized, Option.map_eq_some_iff] at h
    obtain ⟨bs', h1, rfl⟩ := h
    simp [initialized_length h1]

theorem bytes_le (ty : ElemTy) : ty.bytes ≤ 8 := by cases ty <;> decide

/-- A word of the host: its width, its buffer, and that its value fits. -/
theorem cell_facts {l : MemLoc} {w : Nat} {c : Option UInt64} (h : (l, w, c) ∈ D.cells) :
    w = (D.hostTy l.binding).bytes ∧ Dispatch.hostVisible l.storageClass = true ∧ (∃ b ∈ D.mem, b.sc = l.storageClass) ∧
      ∀ u, c = some u → u.toNat < 2 ^ (8 * w) := by
  simp only [Dispatch.cells, List.mem_flatMap, List.mem_filter, List.mem_map, elements] at h
  obtain ⟨b, ⟨hb, hv⟩, ⟨o, c'⟩, ⟨i, -, hi⟩, he⟩ := h
  cases hi; cases he
  refine ⟨rfl, hv, ⟨b, hb, rfl⟩, fun u hu => ?_⟩
  simp only [Option.map_eq_some_iff] at hu
  obtain ⟨bs, h1, rfl⟩ := hu
  have h2 := initialized_length h1
  have h3 : bs.length ≤ (D.hostTy b.binding).bytes := by rw [h2, List.length_take]; exact Nat.min_le_left _ _
  have h4 := bytes_le (D.hostTy b.binding)
  exact Nat.lt_of_lt_of_le (ofLeBytes_lt bs (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The execution of a log -/

section
variable {R : D.Runs} {ex : Memory.Exec} {T : Inv D → Nat → Nat} {now : Nat}

open Classical in
/-- The time of event `n` of the graph: the host's events before the dispatch, the log, the host's events after it. -/
noncomputable def time (R : D.Runs) (ex : Memory.Exec) (T : Inv D → Nat → Nat) (now n : Nat) : Nat :=
  if n < D.pre.length then n
  else if n < D.pre.length + (D.shader R).length then
    D.pre.length + if h : ∃ a : Inv D, a.tid = (ex.ev n).thread then T h.choose (ex.ev n).poIndex else 0
  else now + n

theorem time_pre {n : Nat} (h : n < D.pre.length) : time R ex T now n = n := ite_eq_left h

theorem time_at {n p : Nat} {a : Inv D} {e : LaneEvent} (E : At R ex n a p e) : time R ex T now n = D.pre.length + T a p := by
  have h1 := E.shader
  have h2 : ∃ b : Inv D, b.tid = (ex.ev n).thread := ⟨a, E.thread.symm⟩
  have h3 : h2.choose = a := Inv.tid_inj (h2.choose_spec.trans E.thread)
  unfold time
  rw [ite_eq_right (by have := h1.1; omega), ite_eq_left h1.2]
  simp only [h2, dite_true, h3, E.po]

theorem time_post (j : Nat) : time R ex T now (D.pre.length + (D.shader R).length + j) =
    now + (D.pre.length + (D.shader R).length + j) := by
  unfold time
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

variable (h : Traced D R ex)
include h

theorem pre_kind {n : Nat} (hn : n < D.pre.length) :
    (∃ l w u, (l, w, some u) ∈ D.cells ∧ (ex.ev n).kind = .write l w u false) ∨ (ex.ev n).kind = .deviceAvail ∨
      (ex.ev n).kind = .deviceVis := by
  have hk := (hostPre h.events (R := R) hn).kind
  have hm := List.getElem_mem (l := D.hostWrites ++ [.deviceAvail, .deviceVis]) (n := n) (by simpa [Dispatch.pre_length] using hn)
  rw [← hk] at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Dispatch.hostWrites, List.mem_filterMap] at hm
  rcases hm with ⟨⟨l, w, c⟩, hc, he⟩ | hm
  · cases c with
    | none => cases he
    | some u => simp only [Option.map_some, Option.some.injEq] at he; exact .inl ⟨l, w, u, hc, he.symm⟩
  · exact .inr hm

theorem post_kind {j : Nat} (hj : j < (D.post R.out).length) :
    (∃ l w c, (l, w, c) ∈ D.cells ∧ (ex.ev (D.pre.length + (D.shader R).length + j)).kind = .read l w (R.out l) false) ∨
      (ex.ev (D.pre.length + (D.shader R).length + j)).kind = .deviceAvail ∨
      (ex.ev (D.pre.length + (D.shader R).length + j)).kind = .deviceVis := by
  have hk := (hostPost h.events hj).kind
  have hm := List.getElem_mem (l := [.deviceAvail, .deviceVis] ++
    D.cells.map fun (l, w, _) => EventKind.read l w (R.out l) false) (n := j) (by simpa [post_length] using hj)
  rw [← hk] at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
  rcases hm with hm | ⟨⟨l, w, c⟩, hc, he⟩
  · exact .inr hm
  · exact .inl ⟨l, w, c, hc, he.symm⟩

omit h in
theorem touches_cell (hl : ex.layout = .distinct) {n k : Nat} (ha : (ex.ev n).isAccess = true) (hk : k < (ex.ev n).width) {a : Inv D}
    (ht : (ex.ev n).thread = a.tid) : (ex.ev n).touches ex.layout (cellAt a (ex.ev n).loc k) = true ∧
      (ex.ev n).offset ex.layout (cellAt a (ex.ev n).loc k) = k := by
  have hc : cellAt a (ex.ev n).loc k = (ex.ev n).cell ex.layout k := by
    rw [hl]; simp only [cellAt, MemEvent.cell, MemEvent.base, Layout.distinct, ht]
  rw [hc]; exact cell_touches ha hk

omit h in
theorem cell_of_touches (hl : ex.layout = .distinct) {n : Nat} {c : Cell} (ht : (ex.ev n).touches ex.layout c = true) :
    ∃ k, k < (ex.ev n).width ∧ (ex.ev n).offset ex.layout c = k ∧ c = (ex.ev n).cell ex.layout k := by
  obtain ⟨-, h2, h3, h4, h5⟩ := touches_iff.1 ht
  obtain ⟨hm, al, ad⟩ := c
  simp only at h2 h3 h4 h5
  subst h2 h3
  refine ⟨ad - ((ex.ev n).base ex.layout).addr, by omega, rfl, ?_⟩
  simp only [MemEvent.cell, Cell.mk.injEq, true_and]; omega

omit h in
theorem cell_eq (hl : ex.layout = .distinct) {n k : Nat} {a : Inv D} (ht : (ex.ev n).thread = a.tid) :
    (ex.ev n).cell ex.layout k = cellAt a (ex.ev n).loc k := by
  rw [hl]; simp only [cellAt, MemEvent.cell, MemEvent.base, Layout.distinct, ht]

/-- **The source of a byte.** Where the log has the byte `β` in `c` at time `θ`, the graph has a latest write of `β`
before `σ`, the time that corresponds to `θ`, or initial memory has it. -/
theorem source_of_latest (hdis : Distinct D) {c : Cell} {θ β σ : Nat} (hc : Latest (hostByte D) (events R) T c θ β)
    (h0 : D.pre.length ≤ σ) (h1 : ∀ a p, p < (events R a).length → T a p < θ → D.pre.length + T a p < σ)
    (h2 : ∀ a p, p < (events R a).length → θ < T a p → σ < D.pre.length + T a p)
    (h3 : ∀ a p q, p < (events R a).length → T a p ≤ q → D.pre.length + T a p ≤ D.pre.length + q) :
    (β = startByte D c ∧ ∀ w, ex.W w → ex.touch c w → σ < time R ex T now w) ∨
      ∃ w, ex.W w ∧ ex.touch c w ∧ (ex.ev w).writtenByte ex.layout c = β ∧ time R ex T now w < σ ∧
        ∀ w', ex.W w' → ex.touch c w' → time R ex T now w' ≤ time R ex T now w ∨ σ < time R ex T now w' := by
  -- a write of the graph to `c` is the host's or in the log
  have shader : ∀ w, ex.W w → ex.touch c w → ¬ w < D.pre.length → ∃ a p e γ, At R ex w a p e ∧ p < (events R a).length ∧
      Writes (events R) a p c γ := by
    intro w hW ht hn
    obtain ⟨a, p, e, E⟩ := at_of_shader h (write_shader h hW hn)
    obtain ⟨k, hk, -, hck⟩ := cell_of_touches h.layout ht.2
    refine ⟨a, p, e, _, E, (List.getElem?_eq_some_iff.mp E.get).1, e, (ex.ev w).loc, (ex.ev w).width, (ex.ev w).writtenVal, k,
      E.get, E.write ▸ write_some hW.2, hk, hck.trans (cell_eq h.layout E.thread), rfl⟩
  rcases hc with ⟨hβ, hnone⟩ | ⟨b, q, ⟨f, l, w, v, k, g1, g2, g3, g4, g5⟩, hlt, hlast⟩
  · have later : ∀ w, ex.W w → ex.touch c w → ¬ w < D.pre.length → σ < time R ex T now w := by
      intro w hW ht hn
      obtain ⟨a, p, e, γ, E, hp, hw⟩ := shader w hW ht hn
      rw [time_at E]; exact h2 a p hp (hnone a p γ hw)
    unfold hostByte at hβ
    split at hβ
    · rename_i hex
      obtain ⟨l, w, u, k, hc, hk, hck, hb⟩ := hex.choose_spec
      rw [← hβ] at hb
      obtain ⟨n, hn, hW, hkw⟩ := host_cell h hc
      have fw := write_facts hkw
      have hth := (hostPre h.events (R := R) hn).thread
      have hcell : c = (ex.ev n).cell ex.layout k := by
        rw [hck, h.layout]; simp only [MemEvent.cell, MemEvent.base, Layout.distinct, hth, fw.2.1]
      have ht := cell_touches (L := ex.layout) (isAccess_of_isW fw.1) (k := k) (by rw [fw.2.2.1]; exact hk)
      rw [← hcell] at ht
      refine .inr ⟨n, hW, ⟨hW.1, ht.1⟩, ?_, by rw [time_pre hn]; omega, fun w' hW' ht' => ?_⟩
      · simp only [MemEvent.writtenByte, ht.2, fw.2.2.2, hb]
      · by_cases hn' : w' < D.pre.length
        · left
          by_cases he : w' = n
          · rw [he]; exact Nat.le_refl _
          · exfalso
            obtain ⟨l1, w1, u1, -, k1, i1⟩ := host_write h hn' hW'
            obtain ⟨l2, w2, u2, -, k2, i2⟩ := host_write h hn hW
            refine hostWrites_apart hdis i1 i2 he ?_
            have f1 := write_facts k1
            have f2 := write_facts k2
            have := sloc_distinct h.layout (sloc_iff.2 ⟨c, ht', ⟨hW.1, ht.1⟩⟩)
            rw [f1.2.1, f1.2.2.1, f2.2.1, f2.2.2.1] at this
            exact this
        · exact .inr (later w' hW' ht' hn')
    · rename_i hex
      refine .inl ⟨hβ, fun w hW ht => later w hW ht fun hn => hex ?_⟩
      obtain ⟨l, w', u, hc, hk, -⟩ := host_write h hn hW
      have fw := write_facts hk
      obtain ⟨k, hkw, -, hck⟩ := cell_of_touches h.layout ht.2
      refine ⟨byteOf u k, l, w', u, k, hc, by rw [← fw.2.2.1]; exact hkw, ?_, rfl⟩
      rw [hck, h.layout]
      simp only [MemEvent.cell, MemEvent.base, Layout.distinct, (hostPre h.events (R := R) hn).thread, fw.2.1]
  · obtain ⟨m, F⟩ := at_exists h g1
    have hq := (List.getElem?_eq_some_iff.mp g1).1
    have fw := write_facts (F.write.trans g2)
    have hW : ex.W m := ⟨F.lt, fw.1⟩
    have ht := touches_cell h.layout (isAccess_of_isW fw.1) (k := k) (by rw [fw.2.2.1]; exact g3) F.thread
    rw [fw.2.1, ← g4] at ht
    refine .inr ⟨m, hW, ⟨F.lt, ht.1⟩, ?_, by rw [time_at F]; exact h1 b q hq hlt, fun w' hW' ht' => ?_⟩
    · simp only [MemEvent.writtenByte, ht.2, fw.2.2.2, g5]
    · rw [time_at F]
      by_cases hn : w' < D.pre.length
      · left; rw [time_pre hn]; omega
      · obtain ⟨a, p, e, γ, E, hp, hw⟩ := shader w' hW' ht' hn
        rw [time_at E]
        exact (hlast a p γ hw).imp (h3 a p _ hp) (h2 a p hp)

omit h in
theorem keys_nodup : ∀ {l : List Emit}, (∀ θ, ((ofThread l θ).map (·.poIndex)).Nodup) → (l.map fun e => (e.thread, e.poIndex)).Nodup
  | [], _ => List.nodup_nil
  | e :: l, hn => by
    rw [List.map_cons, List.nodup_cons]
    have hc : ∀ θ, ofThread (e :: l) θ = if e.thread == θ then e :: ofThread l θ else ofThread l θ := fun θ => List.filter_cons
    refine ⟨fun hm => ?_, keys_nodup fun θ => ?_⟩
    · obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      have := hn e.thread
      rw [hc, ite_eq_left (by simp), List.map_cons, List.nodup_cons] at this
      exact this.1 (List.mem_map.mpr ⟨f, by simp [ofThread, hf, he.1], he.2⟩)
    · have := hn θ
      rw [hc] at this
      split at this
      · rw [List.map_cons, List.nodup_cons] at this; exact this.2
      · exact this

/-- An event of an invocation occurs once in the graph. -/
theorem at_index {n m p : Nat} {a : Inv D} {e e' : LaneEvent} (hn : At R ex n a p e) (hm : At R ex m a p e') : n = m := by
  have key : ((D.shader R).map fun e => (e.thread, e.poIndex)).Nodup := by
    have one : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), (((R.trace w g).map (Dispatch.renumber (R.trace w g))).map fun e =>
        (e.thread, e.poIndex)) = (R.trace w g).map fun e => (e.thread, e.poIndex) := by
      intro w g
      rw [List.map_map]
      exact List.map_congr_left fun e _ => by
        simp only [Function.comp, (renumber_same (R.trace w g) e).1, (renumber_same (R.trace w g) e).2.1]
    have nd : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), ((R.trace w g).map fun e => (e.thread, e.poIndex)).Nodup := by
      intro w g
      obtain ⟨s, hs⟩ := h.run w g
      refine keys_nodup fun θ => ?_
      by_cases hθ : ∃ t : Fin D.sgSize, (D.env w g).tid t = θ
      · obtain ⟨t, rfl⟩ := hθ
        rw [(trace_po hs t).2.1]; exact List.nodup_range'
      · have : ofThread (R.trace w g) θ = [] := by
          rw [ofThread, List.filter_eq_nil_iff]
          intro e he hx
          obtain ⟨t, ht, -⟩ := (trace_events hs e he).thread
          exact hθ ⟨t, ht.symm.trans (beq_iff_eq.mp hx)⟩
        rw [this]; exact List.nodup_nil
    have thread_ : ∀ {w : Fin D.numWg} {g : Fin D.sgPerWg} {x : ThreadId × Nat},
        x ∈ (R.trace w g).map (fun e => (e.thread, e.poIndex)) → x.1.workgroup = w.val ∧ x.1.subgroup = g.val := by
      intro w g x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s, hs⟩ := h.run w g
      obtain ⟨t, ht, -⟩ := (trace_events hs e he).thread
      simp only [ht]; exact ⟨rfl, rfl⟩
    unfold Dispatch.shader
    simp only [List.map_flatMap, one]
    refine List.pairwise_flatMap.mpr ⟨fun w _ => List.pairwise_flatMap.mpr ⟨fun g _ => nd w g, ?_⟩, ?_⟩
    · refine (List.nodup_finRange _).imp fun {g g'} hne x hx y hy e => hne (Fin.ext ?_)
      rw [← (thread_ hx).2, ← (thread_ hy).2, e]
    · refine (List.nodup_finRange _).imp fun {w w'} hne x hx y hy e => hne (Fin.ext ?_)
      obtain ⟨g, -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨g', -, hy⟩ := List.mem_flatMap.mp hy
      rw [← (thread_ hx).1, ← (thread_ hy).1, e]
  have at_ : ∀ {n : Nat} {e : LaneEvent}, At R ex n a p e → ∃ hi : n - D.pre.length < ((D.shader R).map fun e => (e.thread, e.poIndex)).length,
      ((D.shader R).map fun e => (e.thread, e.poIndex))[n - D.pre.length] = (a.tid, p) ∧ D.pre.length ≤ n := by
    intro n e E
    obtain ⟨h1, h2⟩ := E.shader
    have hi : n - D.pre.length < (D.shader R).length := by omega
    have he := ev_shader h.events hi
    rw [show D.pre.length + (n - D.pre.length) = n by omega] at he
    refine ⟨by simpa using hi, ?_, h1⟩
    rw [List.getElem_map, ← E.thread, ← E.po, he]; rfl
  obtain ⟨i1, e1, l1⟩ := at_ hn
  obtain ⟨i2, e2, l2⟩ := at_ hm
  have := (List.Nodup.getElem_inj key).1 (e1.trans e2.symm)
  omega

/-- A source of byte `k` of the read `r` that the times justify. -/
def Justified (R : D.Runs) (ex : Memory.Exec) (T : Inv D → Nat → Nat) (now r k : Nat) (o : Option Nat) : Prop :=
  ex.srcOk r k o = true ∧ match o with
    | none => ∀ w, ex.W w → ex.touch ((ex.ev r).cell ex.layout k) w → time R ex T now r < time R ex T now w
    | some w => time R ex T now w < time R ex T now r ∧ ∀ w', ex.W w' → ex.touch ((ex.ev r).cell ex.layout k) w' →
        time R ex T now w' ≤ time R ex T now w ∨ time R ex T now r < time R ex T now w'

variable (hinit : ex.init = fun c => .ofNat (startByte D c)) (hdis : Distinct D) {β : Cell → Nat} (hlog : Log (hostByte D) (events R) T now)
  (hβ : ∀ c, Latest (hostByte D) (events R) T c now (β c)) (hout : R.out = hostOut D β)
include hinit hdis hlog hβ hout

/-- **Every byte that is read has a source.** -/
theorem justified {r k : Nat} (hr : r < ex.size) (hk : k < (ex.ev r).readWidth) : ∃ o, Justified R ex T now r k o := by
  have hR : (ex.ev r).isR = true := by
    cases hx : (ex.ev r).isR
    · simp [MemEvent.readWidth, hx] at hk
    · rfl
  have hkw : k < (ex.ev r).width := by simpa [MemEvent.readWidth, hR] using hk
  have now_ : ∀ a p, p < (events R a).length → T a p < now := fun a p hp => hlog.lt a p hp
  -- in both cases below the log has the byte that is read
  have key : ∀ θ, Latest (hostByte D) (events R) T ((ex.ev r).cell ex.layout k) θ (byteOf (ex.ev r).readVal k) →
      D.pre.length ≤ time R ex T now r →
      (∀ a p, p < (events R a).length → T a p < θ → D.pre.length + T a p < time R ex T now r) →
      (∀ a p, p < (events R a).length → θ < T a p → time R ex T now r < D.pre.length + T a p) →
      ∃ o, Justified R ex T now r k o := by
    intro θ hl h0 h1 h2
    rcases source_of_latest h hdis hl h0 h1 h2 (fun _ _ _ _ h => by omega) with ⟨hz, hn⟩ | ⟨w, hW, ht, hb, hlt, hlast⟩
    · refine ⟨none, ?_, hn⟩
      simp only [srcOk, hinit, hz, beq_iff_eq, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (startByte_lt D _)
    · refine ⟨some w, ?_, hlt, hlast⟩
      have hne : Nat.beq w r = false := by
        cases hx : Nat.beq w r
        · rfl
        · have := Nat.eq_of_beq_eq_true hx; subst this; omega
      simp only [srcOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.blt, Nat.ble_eq]
      exact ⟨⟨⟨⟨hW.1, hne⟩, hW.2⟩, ht.2⟩, hb⟩
  rcases event_cases h.events hr with hn | hn | ⟨j, hj, rfl⟩
  · exfalso
    rcases pre_kind h hn with ⟨_, _, _, -, hx⟩ | hx | hx <;> simp [MemEvent.isR, hx] at hR
  · obtain ⟨a, p, e, E⟩ := at_of_shader h hn
    have hp := (List.getElem?_eq_some_iff.mp E.get).1
    rw [cell_eq h.layout E.thread] at key
    refine key (T a p) (hlog.read a p e _ _ _ k E.get (E.read ▸ read_some hR) hkw) ?_ ?_ ?_ <;> rw [time_at E]
    · omega
    · intro _ _ _ _; omega
    · intro _ _ _ _; omega
  · rcases post_kind h hj with ⟨l, w, c, hc, hx⟩ | hx | hx
    · have f := read_facts (e := ex.ev (D.pre.length + (D.shader R).length + j)) (by rw [hx]; rfl)
      obtain ⟨h1, -⟩ := cell_facts hc
      have hcell : (ex.ev (D.pre.length + (D.shader R).length + j)).cell ex.layout k =
          ⟨.of l.storageClass D.host, .bound l.storageClass l.binding, l.byteAddr + k⟩ := by
        rw [h.layout]; simp only [MemEvent.cell, MemEvent.base, Layout.distinct, (hostPost h.events hj).thread, f.2.1]
      have hv : byteOf (ex.ev (D.pre.length + (D.shader R).length + j)).readVal k =
          β ((ex.ev (D.pre.length + (D.shader R).length + j)).cell ex.layout k) := by
        rw [f.2.2.2, hout, hcell]
        exact valOf_byte (fun k => (hβ _).lt (hostByte_lt D)) (bytes_le _) (by rw [← h1, ← f.2.2.1]; exact hkw)
      refine key now (hv ▸ hβ _) ?_ ?_ ?_ <;> rw [time_post]
      · omega
      · intro a p hp hlt; omega
      · intro a p hp hlt; have := now_ a p hp; omega
    · simp [MemEvent.isR, hx] at hR
    · simp [MemEvent.isR, hx] at hR

variable (hlegal : ∀ a, ∀ e ∈ events R a, Legal e) (hmem : sharedOrInput D.mem = true)
include hlegal hmem

omit h hinit hdis hlog hβ hout hmem hlegal in
theorem none_sem : MemSemMask.none.hasAcq = false ∧ MemSemMask.none.hasRel = false ∧ MemSemMask.none.hasAv = false ∧
    MemSemMask.none.hasVis = false ∧ (∀ c : SemClass, MemSemMask.none.has c.flag = false) :=
  ⟨by decide, by decide, by decide, by decide, fun c => by cases c <;> decide⟩

omit h hinit hdis hlog hβ hout hmem in
/-- An event of the graph is as legal as the event of the invocation. -/
theorem legal_at {n p : Nat} {a : Inv D} {e : LaneEvent} (E : At R ex n a p e) :
    semanticsOk (ex.ev n) = true ∧ accessOk (ex.ev n) = true ∧ (ex.ev n).isA = false ∧
      ((ex.ev n).isCBAR = true → isWgBarrier e.kind = true) := by
  have hl := hlegal a e (List.mem_of_getElem? E.get)
  unfold Legal at hl
  have hk := E.kind
  have h1 := E.scope
  have h2 := E.sem
  have h3 := E.priv
  obtain ⟨m, hev⟩ : ∃ m, ex.ev n = m := ⟨_, rfl⟩
  rw [hev] at hk h1 h2 h3 ⊢
  obtain ⟨i, θ, po, k, m, s, pr⟩ := m
  simp only at hk h1 h2 h3
  subst h1 h2 h3
  rw [← hk] at hl
  rw [← hk]
  cases k <;> exact hl

omit hlegal hinit hdis in
/-- **An execution whose sources the times justify is consistent.** -/
theorem justified_consistent (hlegal : ∀ a, ∀ e ∈ events R a, Legal e) (hsize : ex.rf.length = ex.size)
    (hrow : ∀ r, r < ex.size → (ex.rf.getD r []).length = (ex.ev r).readWidth)
    (hsrc : ∀ r, r < ex.size → ∀ k, k < (ex.ev r).readWidth → Justified R ex T now r k (ex.src r k))
    (hco : ex.co = (List.range ex.size).filter fun i => (ex.ev i).isW) : VulkanConsistent ex := by
  have hP := D.pre_length
  -- the kinds of events
  have kinds : ∀ {n}, n < ex.size → semanticsOk (ex.ev n) = true ∧ accessOk (ex.ev n) = true ∧ (ex.ev n).isA = false ∧
      ((ex.ev n).isCBAR = true → D.IsShader R n) := by
    intro n hn
    have mem_ : ∀ {l w c}, (l, w, c) ∈ D.cells → (SemClass.ofStorage? l.storageClass).isSome = true := by
      intro l w c hc
      obtain ⟨-, hv, ⟨b, hb, e⟩, -⟩ := cell_facts hc
      have := List.all_eq_true.mp hmem b hb
      simp only [Dispatch.hostVisible, Bool.and_eq_true, Bool.not_eq_true'] at hv
      rw [e, hv.1] at this
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at this
      exact this.2
    have width_ : ∀ {l w c}, (l, w, c) ∈ D.cells → (w == 1 || w == 2 || w == 4 || w == 8) = true := by
      intro l w c hc
      rw [(cell_facts hc).1]; cases D.hostTy l.binding <;> rfl
    have dev : ∀ {n p k}, HostEvent D ex n p k → (k = .deviceAvail ∨ k = .deviceVis) → semanticsOk (ex.ev n) = true ∧
        accessOk (ex.ev n) = true ∧ (ex.ev n).isA = false ∧ ((ex.ev n).isCBAR = true → D.IsShader R n) := by
      intro n p k H hk
      have h1 := H.kind; have h2 := H.sem
      rcases hk with rfl | rfl <;>
        simp [semanticsOk, accessOk, MemEvent.isAccess, MemEvent.isR, MemEvent.isW, MemEvent.isA, MemEvent.isBarrier,
          MemEvent.isCBAR, MemEvent.isSync, MemEvent.isACQ, MemEvent.isREL, h1, h2, none_sem]
    rcases event_cases h.events hn with hx | hx | ⟨j, hj, rfl⟩
    · have H := hostPre h.events (R := R) hx
      rcases pre_kind h hx with ⟨l, w, u, hc, hk⟩ | hk
      · have h2 := H.sem
        have hu := (cell_facts hc).2.2.2 u rfl
        have h3 := width_ hc
        have h4 := mem_ hc
        refine ⟨?_, ?_, by simp [MemEvent.isA, hk], by simp [MemEvent.isCBAR, hk]⟩
        · simp [semanticsOk, MemEvent.isR, MemEvent.isW, MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync, MemEvent.isACQ,
            MemEvent.isREL, hk, h2, none_sem]
        · simp only [accessOk, MemEvent.width, MemEvent.readVal, MemEvent.writtenVal, MemEvent.semClass?, MemEvent.loc, hk, h3,
            h4, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Nat.blt, Nat.ble_eq]
          exact .inr ⟨Nat.pos_of_ne_zero (by simp), hu⟩
      · exact dev H (by rw [← H.kind]; exact hk)
    · obtain ⟨a, p, e, E⟩ := at_of_shader h hx
      obtain ⟨h1, h2, h3, -⟩ := legal_at (R := R) hlegal E
      exact ⟨h1, h2, h3, fun _ => hx⟩
    · have H := hostPost h.events (R := R) hj
      rcases post_kind h hj with ⟨l, w, c, hc, hk⟩ | hk
      · have h2 := H.sem
        have h3 := width_ hc
        have h4 := mem_ hc
        have hu : (R.out l).toNat < 2 ^ (8 * w) := by
          have hb := fun k => (hβ ⟨.of l.storageClass D.host, .bound l.storageClass l.binding, l.byteAddr + k⟩).lt (hostByte_lt D)
          rw [hout, hostOut, valOf_toNat hb (bytes_le _), (cell_facts hc).1]
          exact natOf_lt hb _
        refine ⟨?_, ?_, by simp [MemEvent.isA, hk], by simp [MemEvent.isCBAR, hk]⟩
        · simp [semanticsOk, MemEvent.isR, MemEvent.isW, MemEvent.isA, MemEvent.isBarrier, MemEvent.isSync, MemEvent.isACQ,
            MemEvent.isREL, hk, h2, none_sem]
        · simp only [accessOk, MemEvent.width, MemEvent.readVal, MemEvent.writtenVal, MemEvent.semClass?, MemEvent.loc, hk, h3,
            h4, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Nat.blt, Nat.ble_eq]
          exact .inr ⟨hu, Nat.pos_of_ne_zero (by simp)⟩
      · exact dev H (by rw [← H.kind]; exact hk)
  -- two events of a thread are in the order of their numbers, in the graph and in time
  have order : ∀ i j, i < ex.size → j < ex.size → (ex.ev i).thread = (ex.ev j).thread → i ≠ j →
      ((ex.ev i).poIndex < (ex.ev j).poIndex ∧ time R ex T now i < time R ex T now j) ∨
        ((ex.ev j).poIndex < (ex.ev i).poIndex ∧ time R ex T now j < time R ex T now i) := by
    have host : ∀ {n}, n < ex.size → ¬ D.IsShader R n → (ex.ev n).thread = D.host ∧
        ((n < D.pre.length ∧ (ex.ev n).poIndex = n ∧ time R ex T now n = n) ∨
          ∃ j, n = D.pre.length + (D.shader R).length + j ∧ (ex.ev n).poIndex = D.pre.length + j ∧
            time R ex T now n = now + n) := by
      intro n hn hs
      rcases event_cases h.events hn with hx | hx | ⟨j, hj, rfl⟩
      · have H := hostPre h.events (R := R) hx
        exact ⟨H.thread, .inl ⟨hx, H.po, time_pre hx⟩⟩
      · exact absurd hx hs
      · have H := hostPost h.events (R := R) hj
        exact ⟨H.thread, .inr ⟨j, rfl, H.po, time_post j⟩⟩
    intro i j hi hj ht hne
    by_cases hsi : D.IsShader R i <;> by_cases hsj : D.IsShader R j
    · obtain ⟨a, p, e, E⟩ := at_of_shader h hsi
      obtain ⟨b, q, f, F⟩ := at_of_shader h hsj
      obtain rfl : a = b := Inv.tid_inj (E.thread.symm.trans (ht.trans F.thread))
      have hp := (List.getElem?_eq_some_iff.mp E.get).1
      have hq := (List.getElem?_eq_some_iff.mp F.get).1
      rw [E.po, F.po, time_at E, time_at F]
      rcases Nat.lt_trichotomy p q with hx | hx | hx
      · have := hlog.mono a p q hx hq; exact .inl ⟨hx, by omega⟩
      · subst hx; exact absurd (at_index h E F) hne
      · have := hlog.mono a q p hx hp; exact .inr ⟨hx, by omega⟩
    · exact absurd (ht.trans (host hj hsj).1) (h.not_host hsi)
    · exact absurd (ht.symm.trans (host hi hsi).1) (h.not_host hsj)
    · obtain ⟨-, h1⟩ := host hi hsi
      obtain ⟨-, h2⟩ := host hj hsj
      rcases h1 with ⟨a1, a2, a3⟩ | ⟨x, a1, a2, a3⟩ <;> rcases h2 with ⟨b1, b2, b3⟩ | ⟨y, b1, b2, b3⟩ <;>
        rw [a2, a3, b2, b3] <;> omega
  -- the participants of a barrier
  have hbar : ∀ i j, ex.scbarinst i j → time R ex T now i = time R ex T now j ∧ (ex.ev i).memScope = (ex.ev j).memScope ∧
      (ex.ev i).memSem = (ex.ev j).memSem := by
    intro i j hb
    have hs := hb.2.2
    have isC : (ex.ev i).isCBAR = true ∧ (ex.ev j).isCBAR = true := by
      unfold sameBarrier cbarKey at hs
      unfold MemEvent.isCBAR
      cases h1 : (ex.ev i).kind <;> cases h2 : (ex.ev j).kind <;> simp_all
    obtain ⟨a, p, e, E⟩ := at_of_shader h ((kinds hb.1).2.2.2 isC.1)
    obtain ⟨b, q, f, F⟩ := at_of_shader h ((kinds hb.2.1).2.2.2 isC.2)
    have he := (legal_at (R := R) hlegal E).2.2.2 isC.1
    have hf := (legal_at (R := R) hlegal F).2.2.2 isC.2
    simp only [sameBarrier, cbarKey, E.number he, F.number hf, sameInstance, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq,
      E.thread, F.thread, Inv.tid, Env.tid, Dispatch.env] at hs
    obtain ⟨h1, rfl⟩ := hlog.bar a b p q e f (Fin.ext hs.2.2) E.get F.get he hf hs.1.1
    rw [time_at E, time_at F, h1, E.scope, F.scope, E.sem, F.sem]
    exact ⟨rfl, rfl, rfl⟩
  have src_cell : ∀ {c r}, (ex.ev r).isR = true → (ex.ev r).touches ex.layout c = true → ∃ k, k < (ex.ev r).readWidth ∧
      (ex.ev r).offset ex.layout c = k ∧ c = (ex.ev r).cell ex.layout k := by
    intro c r hR ht
    obtain ⟨k, h1, h2⟩ := cell_of_touches h.layout ht
    exact ⟨k, by simpa [MemEvent.readWidth, hR] using h1, h2⟩
  have hT : Timed ex (time R ex T now) := by
    refine ⟨fun i hA => ?_, fun i j hp => ?_, fun i j hb => (hbar i j hb).1, fun i j hs => ?_, fun c w r hr => ?_, fun c r hr => ?_⟩
    · have h1 : (ex.ev i).isA = true := hA.2
      rw [(kinds hA.1).2.2.1] at h1; cases h1
    · have hp := po_iff.1 hp
      have hne : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ hp.2.2.2
      rcases order i j hp.1 hp.2.1 hp.2.2.1 hne with hx | hx
      · exact hx.2
      · have := hp.2.2.2; omega
    · have hs := hs.2.2
      simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hs
      obtain ⟨q, hq, rfl, rfl⟩ := hs
      rw [h.ssw] at hq
      simp only [Dispatch.ssw, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨x, hx, hq⟩ := hq
      obtain ⟨a, p, e, E⟩ := at_of_shader h (n := D.pre.length + x) ⟨by omega, by omega⟩
      have hlt := hlog.lt a p (List.getElem?_eq_some_iff.mp E.get).1
      have hp := time_post (R := R) (ex := ex) (T := T) (now := now) 0
      simp only [Nat.add_zero] at hp
      rcases hq with rfl | rfl | rfl <;> simp only
      · rw [time_pre (by omega), time_at E]; omega
      · rw [time_pre (by omega), time_at E]; omega
      · rw [time_at E, hp]; omega
    · have hr' := hr.2.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hr'
      obtain ⟨k, hk, h1, rfl⟩ := src_cell hr'.1.1 hr'.1.2
      have := (hsrc r hr.2.1 k hk).2
      rw [h1] at hr'
      rw [hr'.2] at this
      exact this
    · have hr' := hr.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hr'
      obtain ⟨k, hk, h1, rfl⟩ := src_cell hr'.1.1 hr'.1.2
      have := (hsrc r hr.1 k hk).2
      rw [h1] at hr'
      rw [hr'.2] at this
      exact this
  refine hT.consistent_of (fun i hi => ?_) (fun i j hi hj ht hne => (order i j hi hj ht hne).imp And.left And.left)
    (fun i hi => (kinds hi).1) (fun i hi => (kinds hi).2.1) (fun i j hb => (hbar i j hb).2) hsize hrow
    (fun r hr k hk => (hsrc r hr k hk).1) (hco ▸ List.nodup_range.filter _) (fun w hw => ?_) (fun w hw hW => ?_)
  · rw [ev_graph h.events (by rw [← size_graph h.events]; exact hi)]; rfl
  · rw [hco] at hw
    simp only [List.mem_filter, List.mem_range] at hw
    exact hw
  · rw [hco]; simp [List.mem_filter, hw, hW]

end

/-- **A log of a whole dispatch is an execution of the Vulkan memory model.** `hrun` and `hcount` say that the traces of
`R` are runs of the subgroups with equally many barriers. -/
theorem Log.consistent {R : D.Runs} {T : Inv D → Nat → Nat} {now : Nat} {β : Cell → Nat}
    (hlog : Log (hostByte D) (events R) T now) (hβ : ∀ c, Latest (hostByte D) (events R) T c now (β c))
    (hout : R.out = hostOut D β) (hlegal : ∀ a, ∀ e ∈ events R a, Legal e) (hmem : sharedOrInput D.mem = true)
    (hdis : Distinct D) (hrun : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), ∃ s,
      Simt.Exec SSO (D.env w g) D.prog (D.start w g) (R.trace w g) s)
    (hcount : ∀ (w : Fin D.numWg) (g g' : Fin D.sgPerWg) (t t' : Fin D.sgSize), D.active w g t = true →
      D.active w g' t' = true → wgBarriers (R.trace w g) ((D.env w g).tid t) =
        wgBarriers (R.trace w g') ((D.env w g').tid t')) :
    ∃ ex : Memory.Exec, Traced D R ex ∧ ex.chains = true ∧ (ex.init = fun c => .ofNat (startByte D c)) ∧ VulkanConsistent ex := by
  classical
  let ex₀ : Memory.Exec := { events := toGraph (D.graph R), rf := [], co := [], refs := (D.graph R).map Dispatch.refOf, ssw := D.ssw R, init := fun c => .ofNat (startByte D c) }
  have h₀ : Traced D R ex₀ := ⟨hrun, hcount, rfl, rfl, rfl, rfl⟩
  let source (r k : Nat) : Option Nat := if h : ∃ o, Justified R ex₀ T now r k o then h.choose else none
  let ex : Memory.Exec := { ex₀ with
    rf := (List.range ex₀.size).map fun r => (List.range (ex₀.ev r).readWidth).map (source r)
    co := (List.range ex₀.size).filter fun i => (ex₀.ev i).isW }
  have h : Traced D R ex := ⟨hrun, hcount, rfl, rfl, rfl, rfl⟩
  have row : ∀ r, r < ex.size → ex.rf.getD r [] = (List.range (ex.ev r).readWidth).map (source r) := by
    intro r hr
    have hr' : r < ex₀.size := hr
    simp only [ex, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr', Option.map_some, Option.getD_some]
    rfl
  refine ⟨ex, h, rfl, rfl, justified_consistent h hlog hβ hout hmem hlegal (by simp [ex]; rfl) (fun r hr => ?_)
    (fun r hr k hk => ?_) rfl⟩
  · rw [row r hr]; simp
  · have hs : ex.src r k = source r k := by
      simp only [src, row r hr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        Option.getD_some]
    have hx := justified h₀ rfl hdis hlog hβ hout (r := r) (k := k) hr hk
    rw [hs]
    simp only [source, hx, dite_true]
    exact hx.choose_spec

#leanspv_verify_axioms source_of_latest
#leanspv_verify_axioms Log.step
#leanspv_verify_axioms Log.consistent

end LeanSpv.Verify
