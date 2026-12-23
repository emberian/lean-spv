import LeanSpv.Verify.LaneWp

/-!
# Kernels that compute one word per invocation (`LeanSpv.Verify.WordMap`)

Many shipped kernels have one shape: invocation `i` reads some words of the buffer at binding 0 and push constants, and
stores at most word `i` of the buffer at binding 1. `WordMap` asks for the run of one invocation, as a function of its
number and of whatever it loads. `WordMap.verified` concludes for dispatches of any size, any subgroup size and any
contents of the buffers: no undefined behaviour, no data race, and the host reads the specified words.
`WordMap.inhabited` says that such dispatches have executions.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-! ## Dispatches of an entry point -/

def Entry.wgSize (e : Entry) : Nat := e.localSize.1 * e.localSize.2.1 * e.localSize.2.2

/-- `vkCmdDispatch(numWg, 1, 1)` with subgroups of `n` invocations. The last subgroup of a workgroup may be partial. -/
def Entry.dispatch (e : Entry) (numWg n : Nat) (mem : Mem) : Dispatch where
  prog := e.prog
  numWg := numWg
  sgPerWg := (e.wgSize + n - 1) / n
  sgSize := n
  active _ g t := decide (g * n + t < e.wgSize)
  regs w g t := e.regs n w g t numWg
  mem := mem

/-- No collectives are met, so what they return does not matter. -/
def noResults : Results := fun _ _ => .scalar .poison

section
variable {e : Entry} {numWg n : Nat} {mem : Mem}

/-- Number of an invocation in the dispatch. -/
def number (a : Inv (e.dispatch numWg n mem)) : Nat := a.w.val * e.wgSize + (a.g.val * n + a.t.val)

/-- The invocation exists: its place is not beyond the workgroup. -/
def Real (a : Inv (e.dispatch numWg n mem)) : Prop := a.g.val * n + a.t.val < e.wgSize

theorem number_inj {a b : Inv (e.dispatch numWg n mem)} (ha : Real a) (hb : Real b) (h : number a = number b) : a = b := by
  obtain ⟨w, g, t⟩ := a
  obtain ⟨w', g', t'⟩ := b
  simp only [number, Real] at h ha hb
  have ht : t.val < n := t.isLt
  have ht' : t'.val < n := t'.isLt
  obtain ⟨h1, h2⟩ := digits (w := e.wgSize) ha hb h
  obtain ⟨h3, h4⟩ := digits ht ht' h2
  rw [Fin.ext h1, Fin.ext h3, Fin.ext h4]

theorem number_lt {a : Inv (e.dispatch numWg n mem)} (ha : Real a) : number a < numWg * e.wgSize := by
  have hw : a.w.val < numWg := a.w.isLt
  have : (a.w.val + 1) * e.wgSize ≤ numWg * e.wgSize := Nat.mul_le_mul_right _ hw
  rw [Nat.succ_mul] at this
  unfold Real at ha; unfold number; omega

theorem number_surj (hn : 0 < n) {i : Nat} (hi : i < numWg * e.wgSize) : ∃ a : Inv (e.dispatch numWg n mem), Real a ∧ number a = i := by
  have hS : 0 < e.wgSize := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hm := Nat.mod_lt i hS
  have h1 : i % e.wgSize / n < (e.wgSize + n - 1) / n := by
    rw [Nat.div_lt_iff_lt_mul hn]
    have := Nat.lt_div_mul_add (a := e.wgSize + n - 1) hn
    omega
  refine ⟨⟨⟨i / e.wgSize, (Nat.div_lt_iff_lt_mul hS).mpr hi⟩, ⟨i % e.wgSize / n, h1⟩, ⟨i % e.wgSize % n, Nat.mod_lt _ hn⟩⟩, ?_, ?_⟩ <;>
    simp only [Real, number] <;> rw [Nat.mul_comm (i % e.wgSize / n), Nat.div_add_mod]
  · exact hm
  · rw [Nat.mul_comm, Nat.div_add_mod]

/-- An invocation at the start, with the built-ins `β`. -/
def Entry.lane (e : Entry) (β : BuiltInVar → Nat → Nat) : Thread :=
  { dyn := .entry e.prog.entry, regs := e.builtIns.map (fun (r, v, c) => (r, .scalar (.u32 (BitVec.ofNat 32 (β v c))))) ++ e.consts }

/-- The built-ins of an invocation. -/
def builtins (a : Inv (e.dispatch numWg n mem)) : BuiltInVar → Nat → Nat := Entry.regs.value e n a.w a.g a.t numWg

theorem start_real {a : Inv (e.dispatch numWg n mem)} (ha : Real a) :
    ((e.dispatch numWg n mem).start a.w a.g).core.threads a.t = e.lane (builtins a) := by
  have h : decide (a.g.val * n + a.t.val < e.wgSize) = true := decide_eq_true ha
  show ({ running := decide (a.g.val * n + a.t.val < e.wgSize), launched := decide (a.g.val * n + a.t.val < e.wgSize), dyn := _, regs := _ } : Thread) = _
  rw [h]; rfl

theorem start_unreal {a : Inv (e.dispatch numWg n mem)} (ha : ¬ Real a) :
    (((e.dispatch numWg n mem).start a.w a.g).core.threads a.t).running = false := decide_eq_false ha

theorem globalId {S : Nat} (h : e.localSize = (S, 1, 1)) {a : Inv (e.dispatch numWg n mem)} (ha : Real a) :
    builtins a .globalInvocationId 0 = number a := by
  have hw : a.w.val < numWg := a.w.isLt
  have hs : e.wgSize = S := by simp [Entry.wgSize, h]
  unfold Real at ha
  rw [hs] at ha
  simp only [builtins, Entry.regs.value, LiftedKernel.builtIn, LiftedKernel.coord, h, number, hs, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ha]

end

/-! ## Memory -/

/-- A buffer of 32-bit words. -/
def wordBuf (b : Nat) (x : List (Option (BitVec 32))) : Buffer := .ofWords .storageBuffer b .u32 (x.map (·.map cellOf))

def pushBuf (p : List (BitVec 32)) : Buffer := { Buffer.ofWords .pushConstant 0 .u32 (p.map (some ∘ cellOf)) with readOnly := true }

/-- Push constants `p`, the words `x` at binding 0, and what binding 1 holds before the dispatch, defined or not. -/
def mapMem (p : List (BitVec 32)) (x : List (BitVec 32)) (y : List (Option (BitVec 32))) : Mem :=
  [pushBuf p, wordBuf 0 (x.map some), wordBuf 1 y]

def inAt (i : Nat) : MemLoc := ⟨.storageBuffer, 0, 4 * i⟩
def outAt (i : Nat) : MemLoc := ⟨.storageBuffer, 1, 4 * i⟩
def pushAt (i : Nat) : MemLoc := ⟨.pushConstant, 0, 4 * i⟩

/-- What an invocation does that is to store `F` at `l`: it reads words of `x` and push constants, and then stores one word
or none. `G` is what holds if all loads so far returned the words of `x`. -/
inductive Does (x : List (BitVec 32)) (l : MemLoc) (F : Option (BitVec 32)) : Prop → List LaneEvent → Prop
  | stop {G : Prop} : (G → F = none) → Does x l F G []
  | store {G : Prop} {v : BitVec 32} : (G → F = some v) → Does x l F G [writeBuf l (word v)]
  | push {G : Prop} {j : Nat} {v : UInt64} {es : List LaneEvent} : Does x l F G es → Does x l F G (readBuf (pushAt j) v :: es)
  | load {G : Prop} {j : Nat} {v : BitVec 32} {es : List LaneEvent} (h : j < x.length) : Does x l F (G ∧ v = x[j]) es →
      Does x l F G (readBuf (inAt j) (word v) :: es)

namespace Does
variable {x : List (BitVec 32)} {l : MemLoc} {F : Option (BitVec 32)} {G : Prop} {es : List LaneEvent}

/-- The accesses. -/
theorem mem (h : Does x l F G es) {e : LaneEvent} (he : e ∈ es) :
    (∃ j v, e = readBuf (pushAt j) v) ∨ (∃ j v, j < x.length ∧ e = readBuf (inAt j) (word v)) ∨ ∃ v, e = writeBuf l (word v) := by
  induction h with
  | stop => cases he
  | store => rw [List.mem_singleton] at he; exact .inr (.inr ⟨_, he⟩)
  | push _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl ⟨_, _, rfl⟩
    · exact ih he
  | load hj _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact .inr (.inl ⟨_, _, hj, rfl⟩)
    · exact ih he

/-- Nothing follows a store. -/
theorem last (h : Does x l F G es) {p : Nat} {e : LaneEvent} {l' : MemLoc} {w : Nat} {u : UInt64} (hp : es[p]? = some e)
    (hw : writeOf e.kind = some (l', w, u)) : p + 1 = es.length ∧ l' = l := by
  induction h generalizing p with
  | stop => simp at hp
  | store =>
    cases p with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; cases hw; exact ⟨rfl, rfl⟩
    | succ p => simp at hp
  | push _ ih | load _ _ ih =>
    cases p with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; cases hw
    | succ p => rw [List.getElem?_cons_succ] at hp; have := ih hp; simp only [List.length_cons]; exact ⟨by omega, this.2⟩

/-- If every load returned the word of `x`, the invocation has stored `F`. -/
theorem result (h : Does x l F G es) (hG : G)
    (hr : ∀ (p j : Nat) (v : BitVec 32) (hj : j < x.length), es[p]? = some (readBuf (inAt j) (word v)) → v = x[j]) {v : BitVec 32} (hF : F = some v) :
    ∃ p : Nat, es[p]? = some (writeBuf l (word v)) := by
  induction h with
  | stop h => rw [h hG] at hF; cases hF
  | store h => rw [h hG] at hF; cases hF; exact ⟨0, rfl⟩
  | push _ ih =>
    obtain ⟨p, hp⟩ := ih hG (fun p j v hj h => hr (p + 1) j v hj (by rw [List.getElem?_cons_succ]; exact h))
    exact ⟨p + 1, by rwa [List.getElem?_cons_succ]⟩
  | load hj _ ih =>
    obtain ⟨p, hp⟩ := ih ⟨hG, hr 0 _ _ hj rfl⟩ (fun p j v hj h => hr (p + 1) j v hj (by rw [List.getElem?_cons_succ]; exact h))
    exact ⟨p + 1, by rwa [List.getElem?_cons_succ]⟩

end Does

/-! ## Accesses -/

section
variable {prog : Prog} {p x : List (BitVec 32)} {y : List (Option (BitVec 32))} {dec : Results} {K : Nat} {P : List LaneEvent → Prop}
  {th : Thread} {b : Block Instr} {k : Nat}

/-- Load of push constant `i`. -/
theorem wp_push (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {r q : Id}
    (hi : b.body[k]? = some (.load r q bare)) (i : Nat) (hp : th.getS q = .ok (.ptr ⟨.pushConstant, 0, 4 * i, .u32⟩)) {v : BitVec 32}
    (hv : p[i]? = some v)
    (h : Wp prog (mapMem p x y) dec K (fun es => P (readBuf (pushAt i) (word v) :: es)) { th.def_ r (.scalar (.u32 v)) with po := th.po + 1 }) :
    Wp prog (mapMem p x y) dec (K + 1) P th := by
  refine .instr hr hb hpc hi (by simp [Instr.cls]) fun rv => ?_
  refine ⟨th.def_ r (.scalar (.u32 v)), mapMem p x y, [(.read (pushAt i) 4 (word v) false, bare)], ?_, h⟩
  have hlt := (List.getElem?_eq_some_iff.mp hv).1
  -- the same words in a buffer that shaders may write
  let m : Mem := [.ofWords .pushConstant 0 .u32 (p.map (some ∘ cellOf))]
  have hm : m.read ⟨.pushConstant, 0, 4 * i, .u32⟩ = .ok (ElemTy.u32.trunc (cellOf v)) :=
    Mem.read_ofWords (i := i) (cells := p.map (some ∘ cellOf)) rfl rfl (by simp [hv])
  have hs : m.resolve ⟨.pushConstant, 0, 4 * i, .u32⟩ = .ok (.ofWords .pushConstant 0 .u32 (p.map (some ∘ cellOf))) :=
    Mem.resolve_ofWords (i := i) rfl rfl (by simpa using hlt)
  have hs' : (mapMem p x y).resolve ⟨.pushConstant, 0, 4 * i, .u32⟩ = .ok (pushBuf p) := by
    unfold Mem.resolve at hs ⊢
    rw [show (mapMem p x y).at? ⟨.pushConstant, 0, 4 * i, .u32⟩ = some (pushBuf p) from rfl]
    rw [show m.at? ⟨.pushConstant, 0, 4 * i, .u32⟩ = some (.ofWords .pushConstant 0 .u32 (p.map (some ∘ cellOf))) from rfl] at hs
    dsimp only at hs ⊢
    split at hs
    · cases hs
    rename_i h1
    split at hs
    · rename_i h2; exact (ite_eq_right h1).trans (ite_eq_left h2)
    · cases hs
  have hl : loadCell .free rv th (mapMem p x y) ⟨.pushConstant, 0, 4 * i, .u32⟩ = .ok (cellOf v) := by
    unfold loadCell
    rw [ite_eq_right (by simp [Ptr.isPrivate])]
    dsimp only
    rw [hs']
    simp only [Res.ok_bind]
    rw [show (pushBuf p).readOnly = true from rfl, ite_eq_left rfl]
    rw [show ElemTy.u32.trunc (cellOf v) = cellOf v from ElemTy.trunc_u32 v] at hm
    unfold Mem.read at hm ⊢
    rw [hs']
    rw [hs] at hm
    exact hm
  simp only [execInstr, hp, Res.ok_bind, Scalar.asPtr, hl, ofCell_u32]
  rfl

/-- Load of an input: any value, and the word of `x` if the loads return what the host has written. -/
theorem wp_in {l : MemLoc} {F : Option (BitVec 32)} {G : Prop} (hr : th.running = true) (hb : prog.block? th.dyn.label = some b)
    (hpc : th.pc = k + 1) {r q : Id} (hi : b.body[k]? = some (.load r q bare)) (i : Nat)
    (hp : th.getS q = .ok (.ptr ⟨.storageBuffer, 0, 4 * i, .u32⟩)) (hlt : i < x.length)
    (h : ∀ v, Wp prog (mapMem p x y) dec K (Does x l F (G ∧ v = x[i])) { th.def_ r (.scalar (.u32 v)) with po := th.po + 1 }) :
    Wp prog (mapMem p x y) dec (K + 1) (Does x l F G) th := by
  refine .instr hr hb hpc hi (by simp [Instr.cls]) fun rv => ?_
  refine ⟨th.def_ r (.scalar (.u32 (loaded rv))), mapMem p x y, [(.read (inAt i) 4 (word (loaded rv)) false, bare)], ?_,
    (h (loaded rv)).mono fun es he => .load hlt he⟩
  have hs : (mapMem p x y).resolve ⟨.storageBuffer, 0, 4 * i, .u32⟩ = .ok (wordBuf 0 (x.map some)) :=
    Mem.resolve_ofWords (i := i) (cells := (x.map some).map (·.map cellOf)) rfl rfl (by simpa using hlt)
  have hl : loadCell .free rv th (mapMem p x y) ⟨.storageBuffer, 0, 4 * i, .u32⟩ = .ok (cellOf (loaded rv)) := by
    unfold loadCell
    rw [ite_eq_right (by simp [Ptr.isPrivate])]
    dsimp only
    rw [hs]
    exact congrArg Res.ok (congrArg UInt64.toBitVec (loadedWord_eq rv))
  simp only [execInstr, hp, Res.ok_bind, Scalar.asPtr, hl, ofCell_u32]
  rfl

/-- Store of an output. -/
theorem wp_out (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {q r : Id}
    (hi : b.body[k]? = some (.store q r bare)) (i : Nat) {v : BitVec 32} (hp : th.getS q = .ok (.ptr ⟨.storageBuffer, 1, 4 * i, .u32⟩))
    (hx : th.getS r = .ok (.u32 v)) (hlt : i < y.length)
    (h : Wp prog (mapMem p x y) dec K (fun es => P (writeBuf (outAt i) (word v) :: es)) { th with pc := th.pc + 1, po := th.po + 1 }) :
    Wp prog (mapMem p x y) dec (K + 1) P th := by
  refine .instr hr hb hpc hi (by simp [Instr.cls]) fun rv => ?_
  have hs := Mem.write_ofWords (m := mapMem p x y) (p := ⟨.storageBuffer, 1, 4 * i, .u32⟩) (sc := .storageBuffer) (bi := 1) (i := i)
    (cells := y.map (·.map cellOf)) (cellOf v) rfl rfl (by simpa using hlt)
  refine ⟨{ th with pc := th.pc + 1 }, (mapMem p x y).set ⟨.storageBuffer, 1, 4 * i, .u32⟩ (cellOf v), [(.write (outAt i) 4 (word v) false, bare)], ?_, h⟩
  have hc : Scalar.toCell .u32 (.u32 v) = .ok (cellOf v) := rfl
  have hw : storeCell th (mapMem p x y) ⟨.storageBuffer, 1, 4 * i, .u32⟩ (cellOf v) =
      .ok (th.priv, (mapMem p x y).set ⟨.storageBuffer, 1, 4 * i, .u32⟩ (cellOf v)) := by
    unfold storeCell; rw [ite_eq_right (by simp [Ptr.isPrivate]), hs]; rfl
  simp only [execInstr, hp, hx, Res.ok_bind, Scalar.asPtr, hc, hw]
  rfl

end

/-! ## The theorem -/

/-- Invocation `i` of a dispatch of `numWg` workgroups stores `F i`. -/
structure WordMap (e : Entry) (numWg : Nat) (p x : List (BitVec 32)) (y : List (Option (BitVec 32))) (F : Nat → Option (BitVec 32)) : Prop where
  row      : ∃ S, e.localSize = (S, 1, 1)
  /-- Invocation numbers fit into 32 bits. -/
  numbers  : numWg * e.wgSize ≤ 2 ^ 32
  steady   : steady e.prog = true
  barriers : fullBarriers e.prog = true
  alone    : noCollectives e.prog = true
  room     : ∀ i v, i < numWg * e.wgSize → F i = some v → i < y.length
  /-- The run of invocation `i`, whatever it loads. -/
  lane     : ∀ i, i < numWg * e.wgSize → ∃ K, ∀ β, β .globalInvocationId 0 = i →
    Wp e.prog (mapMem p x y) noResults K (Does x (outAt i) (F i) True) (e.lane β)

namespace WordMap
variable {e : Entry} {numWg n : Nat} {p x : List (BitVec 32)} {y : List (Option (BitVec 32))} {F : Nat → Option (BitVec 32)}

/-- What an invocation does; one that does not exist does nothing. -/
def Acts (F : Nat → Option (BitVec 32)) (a : Inv (e.dispatch numWg n (mapMem p x y))) (es : List LaneEvent) : Prop :=
  (Real a ∧ Does x (outAt (number a)) (F (number a)) True es) ∨ ¬ Real a ∧ es = []

variable (h : WordMap e numWg p x y F)
include h

theorem runs (a : Inv (e.dispatch numWg n (mapMem p x y))) : ∃ K, Wp e.prog (mapMem p x y) noResults K (Acts F a)
    (((e.dispatch numWg n (mapMem p x y)).start a.w a.g).core.threads a.t) := by
  by_cases ha : Real a
  · obtain ⟨S, hS⟩ := h.row
    obtain ⟨K, hK⟩ := h.lane _ (number_lt ha)
    rw [start_real ha]
    exact ⟨K, (hK _ (globalId hS ha)).mono fun es he => .inl ⟨ha, he⟩⟩
  · exact ⟨0, .halt (start_unreal ha) (.inr ⟨ha, rfl⟩)⟩

omit h in
open Classical in
/-- Invocation `i` may write word `i` of binding 1, and nobody anything else. -/
noncomputable def ownership (D : Dispatch) (number : Inv D → Nat) (Real : Inv D → Prop) : Ownership D where
  grain _ _ := 4
  owner l _ := if h : l.storageClass = .storageBuffer ∧ l.binding = 1 ∧ ∃ a, Real a ∧ number a = l.byteAddr / 4
    then some h.2.2.choose else none

omit h in
theorem owner_none {D : Dispatch} {number : Inv D → Nat} {Real : Inv D → Prop} {l : MemLoc} (hl : ¬ (l.storageClass = .storageBuffer ∧ l.binding = 1))
    (z : Nat × Nat) : (ownership D number Real).owner l z = none := by
  simp only [ownership]
  exact dite_eq_right fun h => hl ⟨h.1, h.2.1⟩

omit h in
theorem owner_out {a : Inv (e.dispatch numWg n (mapMem p x y))} (ha : Real a) (z : Nat × Nat) :
    (ownership _ number Real).owner (outAt (number a)) z = some a := by
  have hx : (outAt (number a)).storageClass = .storageBuffer ∧ (outAt (number a)).binding = 1 ∧
      ∃ b : Inv (e.dispatch numWg n (mapMem p x y)), Real b ∧ number b = (outAt (number a)).byteAddr / 4 :=
    ⟨rfl, rfl, a, ha, by simp only [outAt]; omega⟩
  simp only [ownership, hx]
  obtain ⟨h1, h2⟩ := hx.2.2.choose_spec
  exact congrArg some (number_inj h1 ha (h2.trans (by simp only [outAt]; omega)))

omit h in
theorem allowed {a : Inv (e.dispatch numWg n (mapMem p x y))} {es : List LaneEvent} (h : Acts F a es) {f : LaneEvent} (hf : f ∈ es) (s : Nat) :
    (ownership _ number Real).Ok a s f := by
  have word4 : ∀ {sc : StorageClass} {b i : Nat}, (ownership (e.dispatch numWg n (mapMem p x y)) number Real).Word ⟨sc, b, 4 * i⟩ 4 :=
    ⟨by decide, rfl, Nat.dvd_mul_right _ _⟩
  rcases h with ⟨ha, h⟩ | ⟨-, rfl⟩
  · rcases h.mem hf with ⟨j, v, rfl⟩ | ⟨j, v, -, rfl⟩ | ⟨v, rfl⟩
    · refine ⟨fun l w u hr => ?_, fun l w u hw => by cases hw⟩
      cases hr
      exact ⟨word4, (fun h => by cases h), .inl (owner_none (by rintro ⟨h, -⟩; cases h) _)⟩
    · refine ⟨fun l w u hr => ?_, fun l w u hw => by cases hw⟩
      cases hr
      exact ⟨word4, (fun h => by cases h), .inl (owner_none (by rintro ⟨-, h⟩; cases h) _)⟩
    · refine ⟨fun l w u hr => (by cases hr), fun l w u hw => ?_⟩
      cases hw
      exact ⟨word4, (fun h => by cases h), owner_out ha _⟩
  · cases hf

theorem certified : Certified (e.dispatch numWg n (mapMem p x y)) (mapMem p x y) (fun _ => noResults)
    (fun _ _ z _ => visits [] z) (ownership _ number Real) where
  extent := rfl
  barriers := h.barriers
  meets w g := .of_rows_barriers (K := fun t => Classical.choose (runs h ⟨w, g, t⟩)) (rows := fun _ => []) h.alone
    (fun t o => let ⟨es, h1, _⟩ := Classical.choose_spec (runs h ⟨w, g, t⟩) o; ⟨es, h1⟩) (by simp [rowsOk])
  owned a o K r hr hf q f hq := by
    obtain ⟨K', hK⟩ := runs h a
    obtain ⟨es, h1, h2⟩ := hK o
    rw [rows_run h1 hr hf] at hq ⊢
    exact allowed h2 (List.mem_of_getElem? hq) _

theorem events_eq {pol : SimtStepPolicy} {R : (e.dispatch numWg n (mapMem p x y)).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (e.dispatch numWg n (mapMem p x y)) R ex) (a : Inv (e.dispatch numWg n (mapMem p x y))) : Acts F a (events R a) := by
  obtain ⟨o, h1, -⟩ := (certified h).runs he
  obtain ⟨K, r, hr, hf, hev⟩ := h1 a
  obtain ⟨K', hK⟩ := runs h a
  obtain ⟨es, h2, h3⟩ := hK (o a)
  rw [← hev, rows_run h2 hr hf]; exact h3

omit h in
theorem cell {b : Nat} {z : List (Option (BitVec 32))} (hb : wordBuf b z ∈ mapMem p x y) {i : Nat} {c : Option (BitVec 32)} (hi : z[i]? = some c) :
    ((⟨.storageBuffer, b, 4 * i⟩ : MemLoc), 4, c.map word) ∈ (e.dispatch numWg n (mapMem p x y)).cells := by
  have := mem_cells (D := e.dispatch numWg n (mapMem p x y)) (sc := .storageBuffer) (bi := b) (i := i) (cs := z.map fun c => Option.map cellOf c)
    (c := c.map cellOf) (show wordBuf b z ∈ mapMem p x y from hb) rfl (fun v hv => by
      simp only [List.mem_map, Option.map_eq_some_iff] at hv
      obtain ⟨_, -, u, -, rfl⟩ := hv
      exact ElemTy.trunc_u32 u) (by simp [hi])
  rw [Nat.mul_comm]
  cases c <;> exact this

omit h in
theorem distinct : Distinct (e.dispatch numWg n (mapMem p x y)) := by
  show ([(StorageClass.pushConstant, 0), (.storageBuffer, 0), (.storageBuffer, 1)] : List (StorageClass × Nat)).Nodup
  decide

/-- **What the host reads** after any execution that the memory model allows: `F i` at word `i`. -/
theorem correct (hn : 0 < n) {pol : SimtStepPolicy} {R : (e.dispatch numWg n (mapMem p x y)).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (e.dispatch numWg n (mapMem p x y)) R ex) {i : Nat} (hi : i < numWg * e.wgSize) {v : BitVec 32}
    (hv : F i = some v) : R.out (outAt i) = word v := by
  have C := certified (n := n) h
  have ho := C.owned_runs he
  have hev := events_eq h he
  have hg : (ownership (e.dispatch numWg n (mapMem p x y)) number Real).HostGrain := fun _ _ _ => rfl
  obtain ⟨a, ha, rfl⟩ := number_surj (e := e) (mem := mapMem p x y) hn hi
  rcases hev a with ⟨-, hd⟩ | ⟨hna, -⟩
  · obtain ⟨q, hq⟩ := hd.result trivial (fun q j v hj hq => by
      refine word_inj (read_host he C.barriers ho hg distinct hq rfl
        (cell (z := x.map some) (i := j) (c := some x[j]) (by simp [mapMem]) (by simp [hj])) fun c r f w u hf hw => ?_)
      rcases hev c with ⟨-, hc⟩ | ⟨-, hc⟩
      · have := (hc.last hf hw).2; cases this
      · rw [hc] at hf; cases hf) hv
    have hlt := h.room _ _ hi hv
    refine host_reads he C.barriers ho hg hq rfl (cell (z := y) (c := y[number a]) (by simp [mapMem]) (List.getElem?_eq_getElem hlt)) ?_
    intro c r f w u hf hw
    rcases hev c with ⟨hc, hd'⟩ | ⟨-, hc⟩
    · obtain ⟨h1, h2⟩ := hd'.last hf hw
      have : number a = number c := by simp only [outAt, MemLoc.mk.injEq, true_and] at h2; omega
      obtain rfl := number_inj ha hc this
      exact ⟨rfl, by have := (hd.last hq rfl).1; omega⟩
    · rw [hc] at hf; cases hf
  · exact absurd ha hna

theorem scheduled : Scheduled (e.dispatch numWg n (mapMem p x y)) (mapMem p x y) (fun _ => noResults) (fun _ => []) where
  steady := .of_prog h.steady
  buffers := rfl
  distinct := distinct
  barriers a o K es l hl := by
    obtain ⟨K', hK⟩ := runs h a
    obtain ⟨es', h1, -⟩ := hK o
    exact barriers_of_rows h1 hl

/-- **The dispatch has executions**, under every subgroup model. -/
theorem inhabited (n : Nat) (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol (e.dispatch numWg n (mapMem p x y)) R ex :=
  (certified h).inhabited (scheduled h) pol

/-- **The dispatch is safe and computes `F`**: in subgroups of any size and under every subgroup model nothing is undefined, no
execution that the memory model allows has a data race, and the host reads `F i` at word `i`. -/
theorem verified (n : Nat) :
    let D := e.dispatch numWg n (mapMem p x y)
    (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
      (0 < n → ∀ i v, i < numWg * e.wgSize → F i = some v → R.out (outAt i) = word v) :=
  ⟨(certified h).safe, fun he => ⟨((certified h).raceFree he).1, ((certified h).raceFree he).2, fun hn _ _ hi hv => correct h hn he hi hv⟩⟩

end WordMap

#leanspv_verify_axioms WordMap.verified
#leanspv_verify_axioms WordMap.inhabited

end LeanSpv.Verify
