import LeanSpv.Verify.Separate
import LeanSpv.Verify.TimedLog
import LeanSpv.Vulkan.Lockstep

/-!
# Certified dispatches have executions (`LeanSpv.Verify.Inhabited`)

`kernel_sound` speaks of every `VulkanDispatchExec`. `Certified.inhabited` shows that there is one, for every input and
under every subgroup model, so that what is said of all of them is said of something.

The proof runs the dispatch. A `World` is a state of all subgroups; in each step either one subgroup executes one
instruction in lockstep, or all subgroups of a workgroup execute the barrier at which they have arrived. Loads return the
latest bytes of a `Log`. `Good.progress` finds the next step, because a subgroup in lockstep does not get stuck
(`Lock.progress`) and the invocations of a workgroup come to the same barriers (`Scheduled.barriers`). There is no infinite
run, because each invocation ends whatever it loads.

This needs little of the program beyond what `Certified` asks: no calls, and where an invocation comes, no atomics, no
accesses to whole composites, and no barriers but control barriers of the workgroup (`SteadyRuns`). Those are the
instructions of the kernels in `LeanSpv.Verify.VerifiedKernels` and of compiled sBPF. Push constants are read from initial
memory.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec LeanSpv.Vulkan

variable {D : Dispatch}

/-! ## Programs -/

def _root_.LeanSpv.Simt.Instr.steady : Instr → Bool
  | .load _ _ a => !a.atomic && semanticsOk ⟨0, default, 0, .read default 4 0 false, a.scope, a.sem, a.isPriv⟩
  | .store _ _ a => !a.atomic && semanticsOk ⟨0, default, 0, .write default 4 0 false, a.scope, a.sem, a.isPriv⟩
  | .controlBarrier x m s => x == .workgroup && semanticsOk ⟨0, default, 0, .controlBarrier 0 .workgroup, m, s, false⟩
  | .group .. => true
  | i => i.plain

/-- Plain loads and stores with semantics that the memory model admits, workgroup barriers, subgroup operations, and
instructions without effects on others. -/
def steady (prog : Prog) : Bool := allInstrs prog Instr.steady

theorem steady_callFree {prog : Prog} (h : steady prog = true) : callFree prog = true := by
  simp only [Vulkan.callFree, List.all_eq_true]
  intro b hb i hi
  have := allInstrs_barrier h hb hi
  cases i <;> first | rfl | cases this

/-- Is this the place of a workgroup barrier? -/
def wgPoint (prog : Prog) (x : Dyn × Nat) : Bool := match siteAt prog x.1.label x.2 with
  | some (.instr _ (.controlBarrier .workgroup _ _)) => true
  | _ => false

theorem wgPoint_iff {prog : Prog} {x : Dyn × Nat} : wgPoint prog x = true ↔
    ∃ b m s, siteAt prog x.1.label x.2 = some (.instr b (.controlBarrier .workgroup m s)) := by
  unfold wgPoint
  split
  · rename_i hs; simp [hs]
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨b, m, s, hs⟩
    exact hn _ _ _ hs

theorem wgPoint_meeting {prog : Prog} {x : Dyn × Nat} (h : wgPoint prog x = true) : Meeting prog x := by
  obtain ⟨b, m, s, hs⟩ := wgPoint_iff.1 h
  simp only [Meeting, classAt, hs, Instr.cls]

/-- The event of a control barrier. -/
def barrierAt (prog : Prog) (x : Dyn × Nat) : Option LaneEvent := match siteAt prog x.1.label x.2 with
  | some (.instr _ (.controlBarrier e m s)) => some ⟨.controlBarrier 0 e, m, s, false⟩
  | _ => none

/-- The pointer a lane is about to load through. -/
def loadPtr (prog : Prog) (th : Thread) : Option Ptr := match siteAt prog th.dyn.label th.pc with
  | some (.instr _ (.load _ p _)) => match th.getS p >>= Scalar.asPtr with
    | .ok q => some q
    | .ub _ => none
  | _ => none

/-- What a step of a lane at `th` emits, if its oracle value is `rv`. A load from a read-only buffer returns the contents. -/
structure Emits (prog : Prog) (M : Mem) (th : Thread) (rv : Oracle) (es : List LaneEvent) : Prop where
  one   : es.length ≤ 1
  legal : ∀ e ∈ es, Legal e
  read  : ∀ e ∈ es, ∀ l w v, readOf e.kind = some (l, w, v) →
    (∃ b r p acc, siteAt prog th.dyn.label th.pc = some (.instr b (.load r p acc))) ∧
    ∃ q, loadPtr prog th = some q ∧ l = q.loc ∧ w = q.ty.bytes ∧
      (v = ⟨q.ty.trunc (BitVec.ofNat 64 rv)⟩ ∨ ∃ b x, M.resolve q = .ok b ∧ b.readOnly = true ∧ M.read q = .ok x ∧ v = ⟨x⟩)
  write : ∀ e ∈ es, ∀ x, writeOf e.kind = some x → x.1.storageClass.isInvocationPrivate = false ∧
    ∃ b p v acc, siteAt prog th.dyn.label th.pc = some (.instr b (.store p v acc))
  bar   : wgPoint prog (here th) = true → ∃ e, barrierAt prog (here th) = some e ∧ es = [e] ∧ isWgBarrier e.kind = true
  other : wgPoint prog (here th) = false → ∀ e ∈ es, isWgBarrier e.kind = false

/-- A buffer that a pointer resolves to is one that shaders may write, or an input of the invocation. -/
theorem resolve_kind {M : Mem} (hM : sharedOrInput M = true) {p : Ptr} {b : Buffer} (h : M.resolve p = .ok b) :
    b ∈ M ∧ b.sc = p.sc ∧ b.binding = p.binding ∧
      (b.readOnly = false ∧ p.sc.isInvocationPrivate = false ∧ (SemClass.ofStorage? p.sc).isSome = true ∨
        b.readOnly = true ∧ p.sc.isInvocationPrivate = true) := by
  unfold Mem.resolve Mem.at? at h
  split at h
  · cases h
  · rename_i b' hb
    split at hb
    · cases hb
    · have h1 := List.find?_some hb
      have h0 := List.mem_of_find?_eq_some hb
      have h2 := List.all_eq_true.mp hM b' h0
      simp only [Mem.isAt, Bool.and_eq_true, beq_iff_eq] at h1
      have hb' : b' = b := by
        split at h
        · cases h
        · split at h
          · cases h; rfl
          · cases h
      subst hb'
      refine ⟨h0, h1.1, h1.2, ?_⟩
      rw [← h1.1]
      split at h2
      · rename_i hp; exact .inr ⟨h2, hp⟩
      · rename_i hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact .inl ⟨h2.1, by simpa using hp, h2.2⟩

theorem read_lt {M : Mem} {q : Ptr} {x : BitVec 64} (h : M.read q = .ok x) : x.toNat < 2 ^ (8 * q.ty.bytes) := by
  simp only [Mem.read, Res.bind_eq_ok] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · rename_i bs hi
    cases h
    have h1 := initialized_length hi
    have h2 : bs.length ≤ q.ty.bytes := by rw [h1, List.length_take]; exact Nat.min_le_left _ _
    have h3 := bytes_le q.ty
    exact Nat.lt_of_lt_of_le (ofLeBytes_lt bs (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  · cases h

theorem trunc_lt (ty : ElemTy) (v : BitVec 64) : (ty.trunc v).toNat < 2 ^ (8 * ty.bytes) := by
  cases ty <;> simp only [ElemTy.trunc, ElemTy.bits, ElemTy.bytes, BitVec.toNat_setWidth] <;> omega

theorem toCell_lt {ty : ElemTy} {s : Scalar} {v : BitVec 64} (h : s.toCell ty = .ok v) : v.toNat < 2 ^ (8 * ty.bytes) := by
  cases s <;> simp only [Scalar.toCell] at h
  case u8 x => split at h <;> cases h; subst_vars; have := x.isLt; simp only [ElemTy.bytes, BitVec.toNat_setWidth]; omega
  case u16 x => split at h <;> cases h; subst_vars; have := x.isLt; simp only [ElemTy.bytes, BitVec.toNat_setWidth]; omega
  case u32 x => split at h <;> cases h; subst_vars; have := x.isLt; simp only [ElemTy.bytes, BitVec.toNat_setWidth]; omega
  case u64 x => split at h <;> cases h; subst_vars; have := v.isLt; simp only [ElemTy.bytes]; omega
  all_goals cases h

theorem width_ok (ty : ElemTy) : (ty.bytes == 1 || ty.bytes == 2 || ty.bytes == 4 || ty.bytes == 8) = true := by
  cases ty <;> rfl

theorem laneF_emits {prog : Prog} {M : Mem} (hM : sharedOrInput M = true) {dec : Results} {rv : Oracle} {th : Thread}
    (hp : ∀ b i, siteAt prog th.dyn.label th.pc = some (.instr b i) → i.steady = true)
    {r : Thread × List LaneEvent} (h : laneF prog M dec rv th = some r) : Emits prog M th rv r.2 := by
  have quiet : wgPoint prog (here th) = false → Emits prog M th rv [] := fun hn =>
    ⟨by simp, by simp, by simp, by simp, fun hx => (by rw [hn] at hx; cases hx), by simp⟩
  have point : ∀ {s}, siteAt prog th.dyn.label th.pc = some s → (∀ b m x, s ≠ .instr b (.controlBarrier .workgroup m x)) →
      wgPoint prog (here th) = false := by
    intro s hs hn
    cases hx : wgPoint prog (here th)
    · rfl
    · obtain ⟨b, m, x, hs'⟩ := wgPoint_iff.1 hx
      simp only [here] at hs'
      rw [hs] at hs'
      exact absurd (Option.some.inj hs') (hn b m x)
  unfold laneF at h
  split at h
  · cases h
  · rename_i b x m s _ hs
    cases h
    have hi := hp _ _ hs
    simp only [Instr.steady, Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨rfl, hi⟩ := hi
    have hb : barrierAt prog (here th) = some ⟨.controlBarrier 0 .workgroup, m, s, false⟩ := by simp only [barrierAt, here, hs]
    have hw : wgPoint prog (here th) = true := wgPoint_iff.2 ⟨b, m, s, hs⟩
    refine ⟨by simp, ?_, ?_, ?_, fun _ => ⟨_, hb, rfl, rfl⟩, fun hx => by rw [hw] at hx; cases hx⟩
    · intro e he; rw [List.mem_singleton] at he; subst he; exact ⟨hi, rfl, rfl, fun _ => rfl⟩
    · intro e he; rw [List.mem_singleton] at he; subst he; intro _ _ _ hr; cases hr
    · intro e he; rw [List.mem_singleton] at he; subst he; intro _ hr; cases hr
  · rename_i hs
    split at h
    · cases h
    · cases h; exact quiet (point hs (by simp))
  · split at h
    · cases h
    rename_i th' m evs hx
    cases h
    unfold laneExec at hx
    split at hx
    · rename_i hs
      simp only [Res.bind_eq_ok] at hx
      obtain ⟨_, -, hx⟩ := hx
      cases hx; exact quiet (point hs (by simp))
    · rename_i b i hs
      have hi := hp _ _ hs
      by_cases hl : ∃ r p a, i = .load r p a
      · obtain ⟨r, p, acc, rfl⟩ := hl
        have hw := point hs (by simp)
        simp only [execInstr, Res.bind_eq_ok] at hx
        obtain ⟨s, g1, q, g2, v, g3, g4⟩ := hx
        cases g4
        unfold readEvent
        split
        · exact quiet hw
        rename_i hpr
        simp only [loadCell, hpr, Bool.false_eq_true, ite_false, Res.bind_eq_ok] at g3
        obtain ⟨b', g5, g6⟩ := g3
        have hv : v.toNat < 2 ^ (8 * q.ty.bytes) ∧ (v = q.ty.trunc (BitVec.ofNat 64 rv) ∨
            ∃ b x, M.resolve q = .ok b ∧ b.readOnly = true ∧ M.read q = .ok x ∧ v = x) := by
          split at g6
          · rename_i hr; exact ⟨read_lt g6, .inr ⟨b', v, g5, hr, g6, rfl⟩⟩
          · cases g6; exact ⟨trunc_lt _ _, .inl rfl⟩
        obtain ⟨hv, hw'⟩ := hv
        simp only [Instr.steady, Bool.and_eq_true, Bool.not_eq_true'] at hi
        have hq : loadPtr prog th = some q := by
          simp only [loadPtr, hs, g1, Res.ok_bind, g2]
        refine ⟨by simp, ?_, ?_, ?_, fun hx => (by rw [hw] at hx; cases hx), ?_⟩
        · intro e he
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he
          simp only [Legal, laneEvent, hi.1]
          refine ⟨hi.2, ?_, rfl, fun h => (by cases h)⟩
          have hc : (SemClass.ofStorage? q.sc).isSome = true ∨ q.sc.isInvocationPrivate = true :=
            (resolve_kind hM g5).2.2.2.imp (·.2.2) (·.2)
          have h0 : 0 < 2 ^ (8 * q.ty.bytes) := Nat.two_pow_pos _
          simp only [accessOk, MemEvent.width, MemEvent.readVal, MemEvent.writtenVal, MemEvent.semClass?, MemEvent.loc,
            Ptr.loc, width_ok, Bool.true_and, Bool.or_eq_true,
            Bool.and_eq_true, Nat.blt, Nat.ble_eq]
          exact .inr ⟨⟨hv, h0⟩, hc.elim (fun h => .inl (.inr h)) .inr⟩
        · intro e he l w v hr
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he
          cases hr
          exact ⟨⟨b, r, p, acc, hs⟩, q, hq, rfl, rfl, hw'.imp (congrArg _) fun ⟨b, x, h1, h2, h3, h4⟩ => ⟨b, x, h1, h2, h3, congrArg _ h4⟩⟩
        · intro e he x hr
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; cases hr
        · intro _ e he
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; rfl
      by_cases hst : ∃ p v a, i = .store p v a
      · obtain ⟨p, x, acc, rfl⟩ := hst
        have hw := point hs (by simp)
        simp only [execInstr, Res.bind_eq_ok] at hx
        obtain ⟨s, g1, q, g2, s', g3, v, g4, ms, g5, g6⟩ := hx
        cases g6
        unfold writeEvent
        split
        · exact quiet hw
        rename_i hpr
        simp only [storeCell, hpr, Bool.false_eq_true, ite_false, Res.bind_eq_ok, Mem.write] at g5
        obtain ⟨_, ⟨b', g7, g8⟩, -⟩ := g5
        have hk : q.sc.isInvocationPrivate = false ∧ (SemClass.ofStorage? q.sc).isSome = true := by
          rcases (resolve_kind hM g7).2.2.2 with h | h
          · exact h.2
          · rw [ite_eq_left h.1] at g8; cases g8
        simp only [Instr.steady, Bool.and_eq_true, Bool.not_eq_true'] at hi
        refine ⟨by simp, ?_, ?_, ?_, fun hx => (by rw [hw] at hx; cases hx), ?_⟩
        · intro e he
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he
          simp only [Legal, laneEvent, hi.1]
          refine ⟨hi.2, ?_, rfl, fun h => (by cases h)⟩
          have hc := hk.2
          have hv := toCell_lt g4
          have h0 : 0 < 2 ^ (8 * q.ty.bytes) := Nat.two_pow_pos _
          simp only [accessOk, MemEvent.width, MemEvent.readVal, MemEvent.writtenVal, MemEvent.semClass?, MemEvent.loc,
            Ptr.loc, width_ok, hc, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.or_eq_true,
            Bool.and_eq_true, Nat.blt, Nat.ble_eq]
          exact .inr ⟨h0, hv⟩
        · intro e he l w v hr
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; cases hr
        · intro e he y hy
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; cases hy
          exact ⟨hk.1, b, p, x, acc, hs⟩
        · intro _ e he
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he; rfl
      · have hpl : i.plain = true ∨ (∃ x m s, i = .controlBarrier x m s) ∨ ∃ r op as, i = .group r op as := by
          cases i <;> first
            | exact .inl hi
            | exact absurd ⟨_, _, _, rfl⟩ hl
            | exact absurd ⟨_, _, _, rfl⟩ hst
            | exact .inr (.inl ⟨_, _, _, rfl⟩)
            | exact .inr (.inr ⟨_, _, _, rfl⟩)
        rcases hpl with hpl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have := (plain_pure hpl (fun r p a e => hl ⟨r, p, a, e⟩) (fun p v a e => hst ⟨p, v, a, e⟩) hx).2
          simp only at this
          rw [this]
          exact quiet (point hs (by rintro _ _ _ ⟨⟩; cases hpl))
        · cases hx
        · cases hx
    · rename_i hs
      simp only [Res.bind_eq_ok] at hx
      obtain ⟨_, -, hx⟩ := hx
      cases hx; exact quiet (point hs (by simp))
    · cases hx

/-- An oracle value made of the bytes `f` loads the bytes `f`. -/
theorem loaded_bytes {f : Nat → Nat} (hf : ∀ k, f k < 256) (ty : ElemTy) {k : Nat} (hk : k < ty.bytes) :
    byteOf ⟨ty.trunc (BitVec.ofNat 64 (natOf ty.bytes f))⟩ k = f k := by
  have h : (⟨ty.trunc (BitVec.ofNat 64 (natOf ty.bytes f))⟩ : UInt64) = valOf ty.bytes f := by
    apply UInt64.toNat_inj.1
    rw [valOf_toNat hf (bytes_le ty)]
    have h1 := natOf_lt hf ty.bytes
    show (ty.trunc (BitVec.ofNat 64 (natOf ty.bytes f))).toNat = _
    generalize natOf ty.bytes f = x at h1
    cases ty <;> simp only [ElemTy.trunc, ElemTy.bits, ElemTy.bytes, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢ <;> omega
  rw [h, valOf_byte hf (bytes_le ty) hk]

/-! ## Trails -/

section
variable {prog : Prog} {M : Mem} {dec : Results}

theorem laneTrail_congr {o o' : Nat → Oracle} : ∀ {k : Nat} {th : Thread}, (∀ j, j < k → o j = o' j) →
    laneTrail prog M dec o k th = laneTrail prog M dec o' k th
  | 0, _, _ => rfl
  | k + 1, th, h => by simp only [laneTrail, laneTrail_congr (k := k) fun j hj => h j (by omega), h k (by omega)]

theorem laneTrail_of_laneN {o : Nat → Oracle} {th : Thread} : ∀ {k : Nat} {r : Thread × List LaneEvent},
    laneN prog M dec o k th = some r → ∃ l, laneTrail prog M dec o k th = some (r.1, r.2, l)
  | 0, r, h => by cases h; exact ⟨[], rfl⟩
  | k + 1, r, h => by
    simp only [laneN] at h
    split at h
    · cases h
    rename_i th' es h1
    split at h
    · cases h
    rename_i th'' es' h2
    cases h
    obtain ⟨l, hl⟩ := laneTrail_of_laneN h1
    simp only [laneTrail, hl, h2]
    exact ⟨_, rfl⟩

/-- A longer run has met the others at more points. -/
theorem laneTrail_suffix {o : Nat → Oracle} {th : Thread} {j : Nat} {r : Thread × List LaneEvent × List ((Dyn × Nat) × Nat)}
    (hj : laneTrail prog M dec o j th = some r) : ∀ {K : Nat} {r' : Thread × List LaneEvent × List ((Dyn × Nat) × Nat)},
    j ≤ K → laneTrail prog M dec o K th = some r' → ∃ l, r'.2.2 = l ++ r.2.2
  | 0, r', hle, h => by
    obtain rfl : j = 0 := by omega
    rw [hj] at h; cases h; exact ⟨[], rfl⟩
  | K + 1, r', hle, h => by
    rcases Nat.lt_or_ge K j with hx | hx
    · obtain rfl : j = K + 1 := by omega
      rw [hj] at h; cases h; exact ⟨[], rfl⟩
    · simp only [laneTrail] at h
      split at h
      · cases h
      rename_i th' es l h1
      split at h
      · cases h
      cases h
      obtain ⟨l', hl⟩ := laneTrail_suffix hj hx h1
      simp only at hl
      simp only [hl]
      split
      · exact ⟨_ :: l', rfl⟩
      · exact ⟨l', rfl⟩

end

/-- The workgroup barriers on a list of meeting points. -/
def barriersOf (prog : Prog) (l : List ((Dyn × Nat) × Nat)) : List (Dyn × Nat) := (l.map (·.1)).filter (wgPoint prog)

theorem barriersOf_append (prog : Prog) (l l' : List ((Dyn × Nat) × Nat)) :
    barriersOf prog (l ++ l') = barriersOf prog l ++ barriersOf prog l' := by simp [barriersOf]

/-! ## States of a dispatch -/

/-- The state of every subgroup, with its events and workgroup barriers so far. -/
structure World (D : Dispatch) where
  st    : Fin D.numWg → Fin D.sgPerWg → State D.sgSize
  tr    : Fin D.numWg → Fin D.sgPerWg → List Emit
  sites : Fin D.numWg → Fin D.sgPerWg → List (Dyn × Nat)

namespace World

def th (W : World D) (a : Inv D) : Thread := (W.st a.w a.g).core.threads a.t
def evs (W : World D) (a : Inv D) : List LaneEvent := (ofThread (W.tr a.w a.g) a.tid).map erase

end World

/-- Every run of an invocation executes only instructions that `Instr.steady` allows, and there are no calls. -/
structure SteadyRuns (D : Dispatch) (M : Mem) (dec : Inv D → Results) : Prop where
  calls : callFree D.prog = true
  along : ∀ (a : Inv D) o k r, laneN D.prog M (dec a) o k ((D.start a.w a.g).core.threads a.t) = some r → r.1.running = true →
    ∀ b i, siteAt D.prog r.1.dyn.label r.1.pc = some (.instr b i) → i.steady = true

theorem SteadyRuns.of_prog {M : Mem} {dec : Inv D → Results} (h : Verify.steady D.prog = true) : SteadyRuns D M dec :=
  ⟨steady_callFree h, fun _ _ _ _ _ _ _ _ hs => allInstrs_barrier h (siteAt_mem hs).1 (siteAt_mem hs).2⟩

/-- What the dispatch has to satisfy besides `Certified`. -/
structure Scheduled (D : Dispatch) (M : Mem) (dec : Inv D → Results) (σ : Fin D.numWg → List (Dyn × Nat)) : Prop where
  steady   : SteadyRuns D M dec
  buffers  : sharedOrInput D.mem = true
  distinct : Distinct D
  /-- Every invocation of workgroup `w` comes to the barriers `σ w`, whatever it loads. -/
  barriers : ∀ (a : Inv D) o K es l, laneRows D.prog M (dec a) o K ((D.start a.w a.g).core.threads a.t) = some (false, es, l) →
    barriersOf D.prog l = σ a.w

section
variable {M : Mem} {dec : Inv D → Results}

/-- A state that the dispatch reaches in lockstep, with a log of the events so far. -/
structure Good (M : Mem) (dec : Inv D → Results) (W : World D) (T : Inv D → Nat → Nat) (now : Nat) : Prop where
  run   : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), SiteExec Lockstep (D.env w g) D.prog (D.start w g) (W.tr w g) (W.sites w g) (W.st w g)
  ub    : ∀ w g, (W.st w g).core.ub = none
  lock  : ∀ w g, Lock D.prog (W.st w g).core
  sync  : ∀ w g g', W.sites w g = W.sites w g'
  log   : Log (hostByte D) W.evs T now
  legal : ∀ a, ∀ e ∈ W.evs a, Legal e
  trail : ∀ a, ∃ o k es l, laneTrail D.prog M (dec a) o k ((D.start a.w a.g).core.threads a.t) = some (W.th a, es, l) ∧
    barriersOf D.prog l.reverse = W.sites a.w a.g
  count : ∀ a, (W.evs a).countP (fun e => isWgBarrier e.kind) = (W.sites a.w a.g).length
  /-- Nobody has written an input. -/
  wrote : ∀ a, ∀ e ∈ W.evs a, ∀ x, writeOf e.kind = some x → x.1.storageClass.isInvocationPrivate = false

/-- The subgroup `g` of `w` executes the instruction at `y`, with loads from the memory `β`. -/
structure Moves (M : Mem) (dec : Inv D → Results) (W : World D) (β : Cell → Nat) (w : Fin D.numWg) (g : Fin D.sgPerWg)
    (s' : State D.sgSize) (ev : List Emit) (y : Dyn × Nat) : Prop where
  run   : ∃ c, step Lockstep (D.env w g) D.prog (W.st w g) c = some (s', ev) ∧
    wgSite D.prog (W.st w g) c = if wgPoint D.prog y then [y] else []
  ub    : s'.core.ub = none
  lock  : Lock D.prog s'.core
  lanes : ∀ t : Fin D.sgSize, (s'.core.threads t = (W.st w g).core.threads t ∧ ofThread ev (Inv.tid ⟨w, g, t⟩) = [] ∧
      wgPoint D.prog y = false) ∨
    (here ((W.st w g).core.threads t) = y ∧ ∃ rv, laneF D.prog M (dec ⟨w, g, t⟩) rv ((W.st w g).core.threads t) =
        some (s'.core.threads t, (ofThread ev (Inv.tid ⟨w, g, t⟩)).map erase) ∧
      ∀ q, loadPtr D.prog ((W.st w g).core.threads t) = some q → rv = natOf q.ty.bytes fun k => β (cellAt ⟨w, g, t⟩ q.loc k))
  moved : ∃ t : Fin D.sgSize, ∃ rv es, laneF D.prog M (dec ⟨w, g, t⟩) rv ((W.st w g).core.threads t) = some (s'.core.threads t, es)

variable {part : Fin D.numWg → Fin D.sgPerWg → Dyn × Nat → Fin D.sgSize → Bool} {W : World D} {T : Inv D → Nat → Nat} {now : Nat}

/-- **A subgroup with a running lane can go on.** -/
theorem Good.moves (h : Good M dec W T now) (hp : callFree D.prog = true) (hext : SameShape D.mem M)
    (hm : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), Meets (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g))
    (β : Cell → Nat) (w : Fin D.numWg) (g : Fin D.sgPerWg) {t₀ : Fin D.sgSize}
    (h₀ : ((W.st w g).core.threads t₀).running = true) :
    ∃ y s' ev, (∃ t, ((W.st w g).core.threads t).running = true ∧ here ((W.st w g).core.threads t) = y) ∧
      Moves M dec W β w g s' ev y := by
  obtain ⟨t, ht, hal⟩ := (h.lock w g).progress h₀
  obtain ⟨o, k, hr⟩ : ∃ o k, Vulkan.Runs (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g)
      (W.tr w g) (W.st w g).core o k := by
    obtain ⟨s₂, h2, hc⟩ := (h.run w g).mono (lockstep_weakensTo SSO) (h.ub w g)
    have := subgroup_runs rfl (hm w g) hext rfl h2.exec
    rw [hc] at this; exact this
  have at_y : ∀ {u}, (W.st w g).core.atSite ((W.st w g).core.threads t).dyn ((W.st w g).core.threads t).pc u = true →
      here ((W.st w g).core.threads u) = here ((W.st w g).core.threads t) := fun hu =>
    Prod.ext (at_iff.1 hu).2.1 (at_iff.1 hu).2.2
  have self : (W.st w g).core.atSite ((W.st w g).core.threads t).dyn ((W.st w g).core.threads t).pc t = true :=
    at_iff.2 ⟨ht, rfl, rfl⟩
  by_cases hx : Meeting D.prog (here ((W.st w g).core.threads t))
  · obtain ⟨s', ev, rv, h1, h2, h3, h4, h5⟩ := lockstep_group (env := D.env w g) rfl (hm w g) hr ht hal hx
    refine ⟨_, s', ev, ⟨t, ht, rfl⟩, ⟨.group t, h1, ?_⟩, h2, (h.lock w g).move hp hal (fun u hu => ⟨_, _, h4 u hu⟩)
      (fun u hu => (h5 u hu).1), fun u => ?_, t, _, _, h4 t self⟩
    · unfold wgSite wgPoint
      simp only [here]
      split <;> simp_all
    · cases hu : (W.st w g).core.atSite ((W.st w g).core.threads t).dyn ((W.st w g).core.threads t).pc u
      · refine .inl ⟨(h5 u hu).1, (h5 u hu).2, ?_⟩
        cases hb : wgPoint D.prog (here ((W.st w g).core.threads t))
        · rfl
        · obtain ⟨b, m, s, hs⟩ := wgPoint_iff.1 hb
          have := (hm w g).full _ b .workgroup m s hs rfl t u (by rw [← h3]; exact self)
          rw [← h3, hu] at this; cases this
      · refine .inr ⟨at_y hu, rv u, h4 u hu, fun q hq => ?_⟩
        exfalso
        have hm' : Meeting D.prog (here ((W.st w g).core.threads u)) := by rw [at_y hu]; exact hx
        unfold loadPtr at hq
        split at hq
        · rename_i hs
          simp only [Meeting, here, classAt, hs, Instr.cls] at hm'
          cases hm'
        · cases hq
  · let rv : Fin D.sgSize → Oracle := fun u => match loadPtr D.prog ((W.st w g).core.threads u) with
      | some q => natOf q.ty.bytes fun k => β (cellAt ⟨w, g, u⟩ q.loc k)
      | none => 0
    obtain ⟨c, s', ev, h1, h2, h3, h4, h5⟩ := lockstep_lanes (env := D.env w g) rfl (hm w g) hr ht hal hx rv
    have hb : wgPoint D.prog (here ((W.st w g).core.threads t)) = false := by
      cases hb : wgPoint D.prog (here ((W.st w g).core.threads t))
      · rfl
      · exact absurd (wgPoint_meeting hb) hx
    refine ⟨_, s', ev, ⟨t, ht, rfl⟩, ⟨c, h1, by rw [h2, hb]; rfl⟩, h3, (h.lock w g).move hp hal
      (fun u hu => ⟨_, _, h4 u hu⟩) (fun u hu => (h5 u hu).1), fun u => ?_, t, _, _, h4 t self⟩
    cases hu : (W.st w g).core.atSite ((W.st w g).core.threads t).dyn ((W.st w g).core.threads t).pc u
    · exact .inl ⟨(h5 u hu).1, (h5 u hu).2, hb⟩
    · exact .inr ⟨at_y hu, rv u, h4 u hu, fun q hq => by simp only [rv, hq]⟩

/-! ### One instant of the dispatch -/

/-- A subgroup's part in an instant: its next state, its events, and where it was; or nothing. -/
abbrev Part (D : Dispatch) := Option (State D.sgSize × List Emit × (Dyn × Nat))

/-- The barrier a subgroup executes. -/
def siteOf (prog : Prog) : Part D → List (Dyn × Nat)
  | some (_, _, y) => if wgPoint prog y then [y] else []
  | none => []

def World.next (W : World D) (S : Fin D.numWg → Fin D.sgPerWg → Part D) : World D where
  st w g := match S w g with | some (s, _, _) => s | none => W.st w g
  tr w g := match S w g with | some (_, ev, _) => W.tr w g ++ ev | none => W.tr w g
  sites w g := W.sites w g ++ siteOf D.prog (S w g)

/-- The new events of an invocation. -/
def newEvs (S : Fin D.numWg → Fin D.sgPerWg → Part D) (a : Inv D) : List LaneEvent := match S a.w a.g with
  | some (_, ev, _) => (ofThread ev a.tid).map erase
  | none => []

theorem next_evs (W : World D) (S : Fin D.numWg → Fin D.sgPerWg → Part D) (a : Inv D) :
    (W.next S).evs a = W.evs a ++ newEvs S a := by
  simp only [World.evs, World.next, newEvs]
  split
  · simp only [lane_events_append]
  · simp only [List.append_nil]

/-- The instruction at which a running invocation stands is steady. -/
theorem Good.steady_at (h : Good M dec W T now) (hp : SteadyRuns D M dec) {a : Inv D} (hr : (W.th a).running = true) {b : Block Instr}
    {i : Instr} (hs : siteAt D.prog (W.th a).dyn.label (W.th a).pc = some (.instr b i)) : i.steady = true :=
  let ⟨_, _, _, _, h1, _⟩ := h.trail a
  hp.along a _ _ _ (laneTrail_spec h1).1 hr b i hs

/-- What an invocation does in an instant: nothing, or a step of its run at the place `y` of its subgroup. -/
theorem lane_part (hp : ∀ a : Inv D, (W.th a).running = true → ∀ b i, siteAt D.prog (W.th a).dyn.label (W.th a).pc = some (.instr b i) →
      i.steady = true) (hM : sharedOrInput M = true) {β : Cell → Nat}
    {S : Fin D.numWg → Fin D.sgPerWg → Part D}
    (hS : ∀ w g s ev y, S w g = some (s, ev, y) → Moves M dec W β w g s ev y) (a : Inv D) :
    ((W.next S).th a = W.th a ∧ newEvs S a = [] ∧ siteOf D.prog (S a.w a.g) = []) ∨
      ∃ s ev y rv, S a.w a.g = some (s, ev, y) ∧ here (W.th a) = y ∧
        laneF D.prog M (dec a) rv (W.th a) = some ((W.next S).th a, newEvs S a) ∧ Emits D.prog M (W.th a) rv (newEvs S a) ∧
        ∀ q, loadPtr D.prog (W.th a) = some q → rv = natOf q.ty.bytes fun k => β (cellAt a q.loc k) := by
  cases h : S a.w a.g with
  | none => exact .inl ⟨by simp only [World.th, World.next, h], by simp only [newEvs, h], rfl⟩
  | some x =>
    obtain ⟨s, ev, y⟩ := x
    have hth : (W.next S).th a = s.core.threads a.t := by simp only [World.th, World.next, h]
    have hev : newEvs S a = (ofThread ev a.tid).map erase := by simp only [newEvs, h]
    rcases (hS _ _ _ _ _ h).lanes a.t with ⟨h1, h2, h3⟩ | ⟨h1, rv, h2, h3⟩
    · exact .inl ⟨hth.trans h1, by rw [hev]; exact congrArg (List.map erase) h2, by simp [siteOf, h3]⟩
    · have h2' : laneF D.prog M (dec a) rv (W.th a) = some ((W.next S).th a, newEvs S a) := by rw [hth, hev]; exact h2
      exact .inr ⟨s, ev, y, rv, rfl, h1, h2', laneF_emits hM (hp a (laneF_running (by rw [h2']; rfl))) h2', h3⟩

theorem ofLeBytes_byte : ∀ {bs : List (BitVec 8)} {k : Nat} {b : BitVec 8}, bs.length ≤ 8 → bs[k]? = some b →
    byteOf ⟨ofLeBytes bs⟩ k = b.toNat := by
  have cons : ∀ (b : BitVec 8) (bs : List (BitVec 8)), bs.length < 8 → (ofLeBytes (b :: bs)).toNat = b.toNat + 256 * (ofLeBytes bs).toNat := by
    intro b bs hl
    have h1 := ofLeBytes_lt bs (by omega)
    have h2 : 2 ^ (8 * bs.length) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := b.isLt
    rw [ofLeBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm _ (2 ^ 8), ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  intro bs
  induction bs with
  | nil => intro k b _ h; simp at h
  | cons c bs ih =>
    intro k b hl h
    simp only [List.length_cons] at hl
    have hc := c.isLt
    show ((ofLeBytes (c :: bs)).toNat >>> (8 * k)) % 256 = b.toNat
    rw [cons c bs (by omega)]
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp only [Nat.mul_zero, Nat.shiftRight_zero]; omega
    | succ k =>
      have := ih (by omega) (by simpa using h)
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.shiftRight_add, show (c.toNat + 256 * (ofLeBytes bs).toNat) >>> 8 = (ofLeBytes bs).toNat by
        rw [Nat.shiftRight_eq_div_pow]; omega]
      exact this

theorem initialized_get : ∀ {l : List (Option (BitVec 8))} {bs : List (BitVec 8)}, initialized l = some bs → ∀ {k : Nat} {b : BitVec 8},
    bs[k]? = some b → l[k]? = some (some b)
  | [], _, h, k, b, hk => by cases h; simp at hk
  | none :: _, _, h, _, _, _ => by cases h
  | some c :: l, bs, h, k, b, hk => by
    simp only [initialized, Option.map_eq_some_iff] at h
    obtain ⟨bs', h1, rfl⟩ := h
    cases k with
    | zero => simpa using hk
    | succ k => simpa using initialized_get h1 (by simpa using hk)

theorem mem_shape {m m' : Mem} (h : SameShape m m') {b : Buffer} (hb : b ∈ m') (hr : b.readOnly = true) : b ∈ m := by
  have h1 : bufShape b ∈ m.map bufShape := by rw [show m.map bufShape = m'.map bufShape from h]; exact List.mem_map_of_mem hb
  obtain ⟨b', h2, h3⟩ := List.mem_map.mp h1
  obtain ⟨h4, h5⟩ := readOnly_shape h3
  exact h5 (h4.trans hr) ▸ h2

/-- The latest bytes of a read-only buffer are its contents. -/
theorem Good.input (h : Good M dec W T now) (hext : SameShape D.mem M) (hM : sharedOrInput M = true) (hd : Distinct D) {β : Cell → Nat}
    (hβ : ∀ c, Latest (hostByte D) W.evs T c now (β c)) {q : Ptr} {b : Buffer} {x : BitVec 64} (h1 : M.resolve q = .ok b)
    (h2 : b.readOnly = true) (h3 : M.read q = .ok x) (a : Inv D) {k : Nat} (hk : k < q.ty.bytes) : β (cellAt a q.loc k) = byteOf ⟨x⟩ k := by
  obtain ⟨hb, e1, e2, h4⟩ := resolve_kind hM h1
  have hp : q.sc.isInvocationPrivate = true := by
    rcases h4 with h4 | h4
    · rw [h4.1] at h2; cases h2
    · exact h4.2
  have hc : cellAt a q.loc k = ⟨.invocation a.tid, .bound b.sc b.binding, q.offset + k⟩ := by
    simp only [cellAt, Ptr.loc, Home.of, hp, ite_true, e1, e2]
  have hz : β (cellAt a q.loc k) = hostByte D (cellAt a q.loc k) := by
    rcases hβ (cellAt a q.loc k) with h5 | ⟨b', p, ⟨f, l, w, v, k', g1, g2, -, g4, -⟩, -⟩
    · exact h5.1
    · exfalso
      have := h.wrote b' f (List.mem_of_getElem? g1) _ g2
      simp only [cellAt, Cell.mk.injEq, ObjId.bound.injEq, Ptr.loc] at g4
      rw [← g4.2.1.1, hp] at this; cases this
  have hs : hostByte D (cellAt a q.loc k) = startByte D (cellAt a q.loc k) := by
    unfold hostByte
    rw [dite_eq_right]
    rintro ⟨_, l, w, u, k', g1, -, g3, -⟩
    have hv := (cell_facts g1).2.1
    simp only [cellAt, Cell.mk.injEq, ObjId.bound.injEq, Ptr.loc] at g3
    rw [Dispatch.hostVisible, ← g3.2.1.1, hp] at hv; cases hv
  simp only [Mem.read, h1, Res.ok_bind] at h3
  split at h3
  · rename_i bs hi
    cases h3
    have hl := initialized_length hi
    have hlen : bs.length = q.ty.bytes := by
      have : q.offset + q.ty.bytes ≤ b.bytes.length := by
        unfold Mem.resolve at h1
        split at h1
        · cases h1
        · split at h1
          · cases h1
          · split at h1
            · rename_i hle; cases h1; exact hle
            · cases h1
      rw [hl, List.length_take, List.length_drop]; omega
    obtain ⟨y, hy⟩ : ∃ y, bs[k]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hy' := initialized_get hi hy
    rw [List.getElem?_take_of_lt hk, List.getElem?_drop] at hy'
    rw [hz, hs, hc, startByte_eq hd (mem_shape hext hb h2) (e1 ▸ hp) hy', ofLeBytes_byte (by rw [hlen]; exact bytes_le _) hy]
  · cases h3

/-- **One instant.** Either one subgroup executes an instruction, or several execute workgroup barriers; and the
subgroups of a workgroup execute the same ones. -/
theorem Good.advance (h : Good M dec W T now) (hp : SteadyRuns D M dec) (hext : SameShape D.mem M) (hd : Distinct D) (hM : sharedOrInput M = true) {β : Cell → Nat}
    (hβ : ∀ c, Latest (hostByte D) W.evs T c now (β c)) {S : Fin D.numWg → Fin D.sgPerWg → Part D}
    (hS : ∀ w g s ev y, S w g = some (s, ev, y) → Moves M dec W β w g s ev y)
    (same : ∀ w g g', siteOf D.prog (S w g) = siteOf D.prog (S w g'))
    (apart : ∀ w g w' g' s ev y s' ev' y', S w g = some (s, ev, y) → S w' g' = some (s', ev', y') →
      (w = w' ∧ g = g') ∨ (wgPoint D.prog y = true ∧ wgPoint D.prog y' = true)) :
    Good M dec (W.next S) (stamp W.evs T now) (now + 1) := by
  have part_ := lane_part (W := W) (fun a hr b i hs => h.steady_at hp hr hs) hM hS
  have hb : ∀ c, β c < 256 := fun c => (hβ c).lt (hostByte_lt D)
  -- the barrier events of an invocation are those of its subgroup
  have bar_ : ∀ a, (siteOf D.prog (S a.w a.g) = [] ∧ ∀ e ∈ newEvs S a, isWgBarrier e.kind = false) ∨
      ∃ y e, siteOf D.prog (S a.w a.g) = [y] ∧ here (W.th a) = y ∧ barrierAt D.prog y = some e ∧ newEvs S a = [e] ∧
        isWgBarrier e.kind = true := by
    intro a
    rcases part_ a with ⟨-, h2, h3⟩ | ⟨s, ev, y, rv, h1, h2, -, h4, -⟩
    · exact .inl ⟨h3, by rw [h2]; simp⟩
    · cases hy : wgPoint D.prog y
      · exact .inl ⟨by simp [siteOf, h1, hy], h4.other (by rw [h2]; exact hy)⟩
      · obtain ⟨e, h5, h6, h7⟩ := h4.bar (by rw [h2]; exact hy)
        exact .inr ⟨y, e, by simp [siteOf, h1, hy], h2, by rw [← h2]; exact h5, h6, h7⟩
  have hevs : (W.next S).evs = fun a => W.evs a ++ newEvs S a := funext (next_evs W S)
  refine ⟨fun w g => ?_, fun w g => ?_, fun w g => ?_, fun w g g' => ?_, ?_, fun a e he => ?_, fun a => ?_, fun a => ?_, fun a e he x hx => ?_⟩
  · cases hs : S w g with
    | none => simp only [World.next, hs, siteOf, List.append_nil]; exact h.run w g
    | some x =>
      obtain ⟨s, ev, y⟩ := x
      obtain ⟨c, h1, h2⟩ := (hS w g s ev y hs).run
      simp only [World.next, hs, siteOf, ← h2]
      exact (h.run w g).snoc c h1
  · cases hs : S w g with
    | none => simp only [World.next, hs]; exact h.ub w g
    | some x => simp only [World.next, hs]; exact (hS w g _ _ _ hs).ub
  · cases hs : S w g with
    | none => simp only [World.next, hs]; exact h.lock w g
    | some x => simp only [World.next, hs]; exact (hS w g _ _ _ hs).lock
  · simp only [World.next, h.sync w g g', same w g g']
  · rw [hevs]
    refine h.log.step hβ (fun a => ?_) (fun a b e he f hf hr => ?_) (fun a e he l w v k hr hk => ?_)
      (fun a e he hw b hab => ?_) fun a b hab => ?_
    · rcases part_ a with ⟨-, h2, -⟩ | ⟨_, _, _, _, -, -, -, h4, -⟩
      · rw [h2]; simp
      · exact h4.one
    · -- a load and a store are at different places
      rcases part_ a with ⟨-, h2, -⟩ | ⟨s, ev, y, rv, h1, h2, -, h4, -⟩
      · rw [h2] at he; cases he
      rcases part_ b with ⟨-, g2, -⟩ | ⟨s', ev', y₂, rv', g1, g2, -, g4, -⟩
      · rw [g2] at hf; cases hf
      refine Classical.byContradiction fun hw => ?_
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hr
      obtain ⟨⟨b1, r1, p1, a1, i1⟩, -⟩ := h4.read e he x.1 x.2.1 x.2.2 hx
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hw
      obtain ⟨-, b2, p2, v2, a2, i2⟩ := g4.write f hf u hu
      have j1 : siteAt D.prog y.1.label y.2 = some (.instr b1 (.load r1 p1 a1)) := by rw [← h2]; exact i1
      have j2 : siteAt D.prog y₂.1.label y₂.2 = some (.instr b2 (.store p2 v2 a2)) := by rw [← g2]; exact i2
      rcases apart _ _ _ _ _ _ _ _ _ _ h1 g1 with ⟨e1, e2⟩ | ⟨e1, -⟩
      · rw [← e1, ← e2, h1] at g1
        cases g1
        rw [j1] at j2; cases j2
      · obtain ⟨_, _, _, e3⟩ := wgPoint_iff.1 e1
        rw [j1] at e3; cases e3
    · rcases part_ a with ⟨-, h2, -⟩ | ⟨s, ev, y, rv, -, -, -, h4, h5⟩
      · rw [h2] at he; cases he
      obtain ⟨-, q, h6, rfl, rfl, rfl | ⟨b, x, h7, h8, h9, rfl⟩⟩ := h4.read e he l w v hr
      · rw [h5 q h6]
        exact loaded_bytes (fun k => hb _) q.ty hk
      · exact (h.input hext hM hd hβ h7 h8 h9 a hk).symm
    · obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      simp only at hab
      subst hab
      rcases bar_ ⟨a1, a2, a3⟩ with ⟨-, h1⟩ | ⟨y, e', h1, -, h2, h3, -⟩
      · rw [h1 e he] at hw; cases hw
      rcases bar_ ⟨a1, b2, b3⟩ with ⟨g1, -⟩ | ⟨y', e'', g1, -, g2, g3, -⟩
      · rw [same a1 b2 a2, h1] at g1; cases g1
      · rw [same a1 b2 a2, h1] at g1
        cases g1
        rw [h2] at g2; cases g2
        rw [h3, List.mem_singleton] at he
        rw [g3, he]
    · rw [h.count a, h.count b]
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      simp only at hab
      subst hab
      exact congrArg List.length (h.sync _ _ _)
  · rw [next_evs] at he
    rcases List.mem_append.mp he with he | he
    · exact h.legal a e he
    · rcases part_ a with ⟨-, h2, -⟩ | ⟨_, _, _, _, -, -, -, h4, -⟩
      · rw [h2] at he; cases he
      · exact h4.legal e he
  · obtain ⟨o, k, es, l, h1, h2⟩ := h.trail a
    rcases part_ a with ⟨g1, -, g3⟩ | ⟨s, ev, y, rv, g1, g2, g3, -, -⟩
    · exact ⟨o, k, es, l, by rw [g1]; exact h1, by simp only [World.next, g3, List.append_nil]; exact h2⟩
    · refine ⟨fun j => if j = k then rv else o j, k + 1, es ++ newEvs S a,
        if Meeting D.prog (here (W.th a)) then (here (W.th a), k) :: l else l, ?_, ?_⟩
      · simp only [laneTrail]
        rw [laneTrail_congr (o' := o) fun j hj => by simp [Nat.ne_of_lt hj], h1]
        simp only [ite_true, g3]
      · have hs : siteOf D.prog (S a.w a.g) = if wgPoint D.prog y then [y] else [] := by simp only [siteOf, g1]
        simp only [World.next, hs]
        split
        · rw [List.reverse_cons, barriersOf_append, h2, g2]
          congr 1
          cases hy : wgPoint D.prog y <;> simp [barriersOf, hy]
        · rename_i hn
          have hy : wgPoint D.prog y = false := by
            cases hy : wgPoint D.prog y
            · rfl
            · exact absurd (wgPoint_meeting (g2 ▸ hy)) hn
          rw [h2, hy]; simp
  · rw [next_evs, List.countP_append, h.count a]
    simp only [World.next, List.length_append]
    congr 1
    rcases bar_ a with ⟨h1, h2⟩ | ⟨y, e, h1, -, -, h3, h4⟩
    · rw [h1, List.countP_eq_zero.mpr fun e he => by rw [h2 e he]; simp]; rfl
    · rw [h1, h3]; simp [h4]
  · rw [next_evs] at he
    rcases List.mem_append.mp he with he | he
    · exact h.wrote a e he x hx
    · rcases part_ a with ⟨-, h2, -⟩ | ⟨_, _, _, _, -, -, -, h4, -⟩
      · rw [h2] at he; cases he
      · exact (h4.write e he x hx).1

/-! ### The next instant -/

/-- A step of the run of an invocation. -/
def LaneStep (M : Mem) (dec : Inv D → Results) (a : Inv D) (th' th : Thread) : Prop :=
  ∃ rv es, laneF D.prog M (dec a) rv th = some (th', es)

/-- An invocation at a barrier has it next on the list of its workgroup, and one that has ended has them all. -/
theorem Good.ahead (h : Good M dec W T now) {σ : Fin D.numWg → List (Dyn × Nat)} (hs : Scheduled D M dec σ)
    (hm : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), Meets (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g))
    (a : Inv D) : ((W.th a).running = false → W.sites a.w a.g = σ a.w) ∧
      ((W.th a).running = true → wgPoint D.prog (here (W.th a)) = true →
        ∃ rest, σ a.w = W.sites a.w a.g ++ here (W.th a) :: rest) := by
  obtain ⟨o, k, es, l, h1, h2⟩ := h.trail a
  constructor
  · intro hr
    have := hs.barriers a o k es l.reverse (by simp only [laneRows, h1, Option.map_some, hr])
    rw [← this, h2]
  · intro hr hw
    obtain ⟨K, r, h3, h4⟩ := (hm a.w a.g).finish a.t o
    obtain ⟨l', h5⟩ := laneTrail_of_laneN h3
    have h6 := (laneTrail_spec h1).1
    have hlt : k < K := by
      rcases laneN_final h3 h4 h6 with h7 | ⟨-, h7⟩
      · exact h7.1
      · rw [← h7] at h4; simp only at h4; rw [hr] at h4; cases h4
    have h7 : (laneN D.prog M (dec a) o (k + 1) ((D.start a.w a.g).core.threads a.t)).isSome :=
      laneN_some_of_le hlt (by rw [h3]; rfl)
    obtain ⟨r', h8⟩ := Option.isSome_iff_exists.mp h7
    obtain ⟨l₁, h9⟩ := laneTrail_of_laneN h8
    have h10 : l₁ = (here (W.th a), k) :: l := by
      simp only [laneTrail, h1] at h9
      split at h9
      · cases h9
      · simp only [wgPoint_meeting hw, ite_true, Option.some.injEq, Prod.mk.injEq] at h9
        exact h9.2.2.symm
    obtain ⟨l₂, h11⟩ := laneTrail_suffix h9 hlt h5
    simp only at h11
    have h12 := hs.barriers a o K r.2 l'.reverse (by simp only [laneRows, h5, Option.map_some, h4])
    rw [h11, h10, List.reverse_append, List.reverse_cons, barriersOf_append, barriersOf_append, h2] at h12
    refine ⟨barriersOf D.prog l₂.reverse, ?_⟩
    rw [← h12, List.append_assoc]
    simp [barriersOf, hw]

/-- **While an invocation is running, there is a next instant.** -/
theorem Good.progress (h : Good M dec W T now) {σ : Fin D.numWg → List (Dyn × Nat)} (hs : Scheduled D M dec σ)
    (hext : SameShape D.mem M) (hM : sharedOrInput M = true)
    (hm : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), Meets (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g))
    {a : Inv D} (ha : (W.th a).running = true) :
    ∃ W' T' now', Good M dec W' T' now' ∧ (∀ b, W'.th b = W.th b ∨ LaneStep M dec b (W'.th b) (W.th b)) ∧
      ∃ b, LaneStep M dec b (W'.th b) (W.th b) := by
  classical
  have hβ : ∀ c, Latest (hostByte D) W.evs T c now (h.log.cur c).choose := fun c => (h.log.cur c).choose_spec
  generalize hβ' : (fun c => (h.log.cur c).choose) = β at hβ
  have hβ : ∀ c, Latest (hostByte D) W.evs T c now (β c) := fun c => by rw [← hβ']; exact (h.log.cur c).choose_spec
  -- it is enough to say who moves
  have done : ∀ S : Fin D.numWg → Fin D.sgPerWg → Part D,
      (∀ w g s ev y, S w g = some (s, ev, y) → Moves M dec W β w g s ev y) →
      (∀ w g g', siteOf D.prog (S w g) = siteOf D.prog (S w g')) →
      (∀ w g w' g' s ev y s' ev' y', S w g = some (s, ev, y) → S w' g' = some (s', ev', y') →
        (w = w' ∧ g = g') ∨ (wgPoint D.prog y = true ∧ wgPoint D.prog y' = true)) →
      (∃ w g s ev y, S w g = some (s, ev, y)) →
      ∃ W' T' now', Good M dec W' T' now' ∧ (∀ b, W'.th b = W.th b ∨ LaneStep M dec b (W'.th b) (W.th b)) ∧
        ∃ b, LaneStep M dec b (W'.th b) (W.th b) := by
    rintro S h1 h2 h3 ⟨w, g, s, ev, y, hS⟩
    refine ⟨_, _, _, h.advance hs.steady hext hs.distinct hM hβ h1 h2 h3, fun b => ?_, ?_⟩
    · rcases lane_part (W := W) (fun a hr b i hs' => h.steady_at hs.steady hr hs') hM h1 b with ⟨h4, -⟩ | ⟨_, _, _, rv, -, -, h4, -⟩
      · exact .inl h4
      · exact .inr ⟨rv, _, h4⟩
    · obtain ⟨t, rv, es, h4⟩ := (h1 w g s ev y hS).moved
      refine ⟨⟨w, g, t⟩, rv, es, ?_⟩
      have : (W.next S).th ⟨w, g, t⟩ = s.core.threads t := by simp only [World.th, World.next, hS]
      rw [this]; exact h4
  by_cases hx : ∃ w g s ev y, Moves M dec W β w g s ev y ∧ wgPoint D.prog y = false
  · -- one subgroup executes an instruction other than a workgroup barrier
    obtain ⟨w, g, s, ev, y, h1, h2⟩ := hx
    have inv : ∀ {w' g' x}, (if w' = w ∧ g' = g then some (s, ev, y) else none : Part D) = some x →
        (w' = w ∧ g' = g) ∧ (s, ev, y) = x := by
      intro w' g' x hx
      split at hx
      · rename_i he; exact ⟨he, Option.some.inj hx⟩
      · cases hx
    refine done (fun w' g' => if w' = w ∧ g' = g then some (s, ev, y) else none) (fun w' g' s' ev' y' hS => ?_)
      (fun w' g₁ g₂ => ?_) (fun w₁ g₁ w₂ g₂ _ _ _ _ _ _ e1 e2 => ?_) ⟨w, g, s, ev, y, by simp⟩
    · obtain ⟨⟨rfl, rfl⟩, he⟩ := inv hS
      cases he; exact h1
    · have : ∀ g', siteOf D.prog (if w' = w ∧ g' = g then some (s, ev, y) else none : Part D) = [] := by
        intro g'; split <;> simp [siteOf, h2]
      rw [this, this]
    · obtain ⟨⟨rfl, rfl⟩, -⟩ := inv e1
      obtain ⟨⟨rfl, rfl⟩, -⟩ := inv e2
      exact .inl ⟨rfl, rfl⟩
  · -- every subgroup that is still running has arrived at a workgroup barrier
    have arrived : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg) (t₀ : Fin D.sgSize), ((W.st w g).core.threads t₀).running = true →
        ∃ y s ev rest, Moves M dec W β w g s ev y ∧ wgPoint D.prog y = true ∧ σ w = W.sites w g ++ y :: rest := by
      intro w g t₀ h₀
      obtain ⟨y, s, ev, ⟨t, ht, hy⟩, h1⟩ := h.moves hs.steady.calls hext hm β w g h₀
      have hw : wgPoint D.prog y = true := by
        cases hw : wgPoint D.prog y
        · exact absurd ⟨w, g, s, ev, y, h1, hw⟩ hx
        · rfl
      obtain ⟨rest, hr⟩ := (h.ahead hs hm ⟨w, g, t⟩).2 ht (by show wgPoint D.prog (here ((W.st w g).core.threads t)) = true; rw [hy]; exact hw)
      refine ⟨y, s, ev, rest, h1, hw, ?_⟩
      have hr' : σ w = W.sites w g ++ here ((W.st w g).core.threads t) :: rest := hr
      rw [hy] at hr'; exact hr'
    obtain ⟨y, s₀, ev₀, rest, h1, h2, h3⟩ := arrived a.w a.g a.t ha
    -- and so have all subgroups of the workgroup, at the same one
    have all_ : ∀ g', ∃ x : State D.sgSize × List Emit, Moves M dec W β a.w g' x.1 x.2 y := by
      intro g'
      cases hr : ((W.st a.w g').core.threads a.t).running
      · exfalso
        have h4 := (h.ahead hs hm ⟨a.w, g', a.t⟩).1 hr
        have h5 : W.sites a.w g' = σ a.w := h4
        rw [h3, h.sync a.w g' a.g] at h5
        have := congrArg List.length h5
        simp at this
      · obtain ⟨y', s, ev, rest', g1, -, g3⟩ := arrived a.w g' a.t hr
        rw [h3, h.sync a.w g' a.g] at g3
        have := List.append_cancel_left g3
        cases this
        exact ⟨(s, ev), g1⟩
    let S : Fin D.numWg → Fin D.sgPerWg → Part D := fun w g =>
      if w = a.w then some ((all_ g).choose.1, (all_ g).choose.2, y) else none
    have inv : ∀ {w g s ev y'}, S w g = some (s, ev, y') → w = a.w ∧ y' = y ∧ s = (all_ g).choose.1 ∧ ev = (all_ g).choose.2 := by
      intro w g s ev y' hS
      simp only [S] at hS
      split at hS
      · rename_i he; cases hS; exact ⟨he, rfl, rfl, rfl⟩
      · cases hS
    refine done S (fun w g s ev y' hS => ?_) (fun w g₁ g₂ => ?_) (fun w₁ g₁ w₂ g₂ _ _ _ _ _ _ e1 e2 => ?_)
      ⟨a.w, a.g, _, _, y, by simp only [S, ite_true]; rfl⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := inv hS
      exact (all_ g).choose_spec
    · simp only [S]; split <;> rfl
    · rw [(inv e1).2.1, (inv e2).2.1]; exact .inr ⟨h2, h2⟩

/-! ### The end -/

/-- A lane that ends whatever it loads makes no infinite run. -/
theorem lane_acc {prog : Prog} {dec : Results} {th : Thread}
    (h : ∀ o, ∃ K r, laneN prog M dec o K th = some r ∧ r.1.running = false) :
    Acc (fun th' th => ∃ rv es, laneF prog M dec rv th = some (th', es)) th := by
  classical
  let r : Thread → Thread → Prop := fun th' th => ∃ rv es, laneF prog M dec rv th = some (th', es)
  refine Classical.byContradiction fun hn => ?_
  have more : ∀ x : { x // ¬ Acc r x }, ∃ y : { x // ¬ Acc r x }, r y.1 x.1 := by
    rintro ⟨x, hx⟩
    refine Classical.byContradiction fun hy => hx ⟨x, fun y hr => Classical.byContradiction fun hy' => hy ⟨⟨y, hy'⟩, hr⟩⟩
  let f : Nat → { x // ¬ Acc r x } := fun n => Nat.rec ⟨th, hn⟩ (fun _ x => (more x).choose) n
  have step_ : ∀ n, r (f (n + 1)).1 (f n).1 := fun n => (more (f n)).choose_spec
  let o : Nat → Oracle := fun n => (step_ n).choose
  have run_ : ∀ n, ∃ es, laneN prog M dec o n th = some ((f n).1, es) := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨es, h1⟩ := ih
      obtain ⟨es', h2⟩ := (step_ n).choose_spec
      exact ⟨es ++ es', by simp only [laneN, h1]; rw [show laneF prog M dec (o n) (f n).1 = _ from h2]⟩
  obtain ⟨K, r', h1, h2⟩ := h o
  obtain ⟨es, h3⟩ := run_ K
  rw [h1] at h3
  cases h3
  obtain ⟨es', h4⟩ := (step_ K).choose_spec
  rw [laneF_running (rv := (step_ K).choose) (by rw [h4]; rfl)] at h2
  cases h2

/-- Of finitely many runs, none of them infinite, some can go on at each step only finitely often. -/
theorem family_acc {ι α : Type} [DecidableEq ι] {r : ι → α → α → Prop} : ∀ (l : List ι) (f : ι → α), (∀ i ∈ l, Acc (r i) (f i)) →
    Acc (fun f' f : ι → α => (∀ i, f' i = f i ∨ r i (f' i) (f i)) ∧ (∀ i, i ∉ l → f' i = f i) ∧ ∃ i ∈ l, r i (f' i) (f i)) f
  | [], f, _ => ⟨f, fun _ ⟨_, _, _, h, _⟩ => by cases h⟩
  | a :: l, f, hf => by
    have keep : ∀ {f f' : ι → α}, (∀ i ∈ l, Acc (r i) (f i)) → (∀ i, f' i = f i ∨ r i (f' i) (f i)) → ∀ i ∈ l, Acc (r i) (f' i) := by
      intro f f' hf h i hi
      rcases h i with h | h
      · rw [h]; exact hf i hi
      · exact (hf i hi).inv h
    have key : ∀ x, Acc (r a) x → ∀ f : ι → α, f a = x → (∀ i ∈ l, Acc (r i) (f i)) →
        Acc (fun f' f : ι → α => (∀ i, f' i = f i ∨ r i (f' i) (f i)) ∧ (∀ i, i ∉ a :: l → f' i = f i) ∧
          ∃ i ∈ a :: l, r i (f' i) (f i)) f := by
      intro x hx
      induction hx with
      | intro x _ ihx =>
        intro f hfa hfl
        have hl := family_acc l f hfl
        induction hl with
        | intro f _ ihl =>
          refine ⟨f, fun f' ⟨h1, h2, i, hi, hr⟩ => ?_⟩
          by_cases ha : r a (f' a) (f a)
          · exact ihx (f' a) (hfa ▸ ha) f' rfl (keep hfl h1)
          · have hfa' : f' a = f a := (h1 a).resolve_right ha
            have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left fun e => ha (e ▸ hr)
            refine ihl f' ⟨h1, fun j hj => ?_, i, hil, hr⟩ (hfa'.trans hfa) (keep hfl h1)
            by_cases hja : j = a
            · rw [hja, hfa']
            · exact h2 j (by simp [hja, hj])
    exact key _ (hf a (by simp)) f rfl fun i hi => hf i (by simp [hi])

/-- All invocations of a dispatch. -/
def allInvs (D : Dispatch) : List (Inv D) := (List.finRange D.numWg).flatMap fun w =>
  (List.finRange D.sgPerWg).flatMap fun g => (List.finRange D.sgSize).map fun t => ⟨w, g, t⟩

theorem mem_allInvs (a : Inv D) : a ∈ allInvs D := by
  simp only [allInvs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨a.w, a.g, a.t, rfl⟩

/-- **The dispatch comes to its end.** -/
theorem Good.finish {σ : Fin D.numWg → List (Dyn × Nat)} (hs : Scheduled D M dec σ)
    (hext : SameShape D.mem M) (hM : sharedOrInput M = true)
    (hm : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), Meets (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g))
    (h : Good M dec W T now) (hacc : ∀ a, Acc (LaneStep M dec a) (W.th a)) :
    ∃ W' T' now', Good M dec W' T' now' ∧ ∀ a, (W'.th a).running = false := by
  have := family_acc (allInvs D) W.th fun a _ => hacc a
  generalize hf : W.th = f at this
  induction this generalizing W T now with
  | intro f _ ih =>
    subst hf
    by_cases hr : ∃ a, (W.th a).running = true
    · obtain ⟨a, ha⟩ := hr
      obtain ⟨W', T', now', h1, h2, b, h3⟩ := h.progress hs hext hM hm ha
      refine ih W'.th ⟨h2, fun i hi => absurd (mem_allInvs i) hi, b, mem_allInvs b, h3⟩ h1 (fun a => ?_) rfl
      rcases h2 a with h4 | h4
      · rw [h4]; exact hacc a
      · exact (hacc a).inv h4
    · exact ⟨W, T, now, h, fun a => by
        cases hx : (W.th a).running
        · rfl
        · exact absurd ⟨a, hx⟩ hr⟩

theorem sharedOrInput_shape {M' : Mem} (h : SameShape M' M) (hM : sharedOrInput M' = true) : sharedOrInput M = true := by
  have key : ∀ m : Mem, sharedOrInput m = (m.map bufShape).all fun s =>
      if s.1.isInvocationPrivate then s.2.2.2.isSome else !s.2.2.2.isSome && (SemClass.ofStorage? s.1).isSome := by
    intro m
    simp only [sharedOrInput, List.all_map]
    congr 1; funext b
    obtain ⟨sc, i, bs, r⟩ := b
    cases r <;> rfl
  rw [key] at hM ⊢
  rw [← show M'.map bufShape = M.map bufShape from h]; exact hM

/-- **A dispatch whose lanes meet has an execution** under every subgroup model, and in it the host's inputs are those of
the dispatch. -/
theorem exists_exec {σ : Fin D.numWg → List (Dyn × Nat)} (hs : Scheduled D M dec σ) (hext : SameShape D.mem M)
    (hm : ∀ (w : Fin D.numWg) (g : Fin D.sgPerWg), Meets (D.env w g) D.prog M (fun t => dec ⟨w, g, t⟩) (D.start w g).core.threads (part w g))
    (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol D R ex := by
  have hM := sharedOrInput_shape hext hs.buffers
  let W₀ : World D := ⟨fun w g => D.start w g, fun _ _ => [], fun _ _ => []⟩
  have h₀ : Good M dec W₀ (fun _ _ => 0) 0 := ⟨fun _ _ => .nil, fun _ _ => rfl, fun _ _ => Lock.init, fun _ _ _ => rfl,
    Log.empty _, fun _ _ h => (by cases h), fun a => ⟨fun _ => 0, 0, [], [], rfl, rfl⟩, fun _ => rfl, fun _ _ h => (by cases h)⟩
  obtain ⟨W, T, now, h, hend⟩ := Good.finish hs hext hM hm h₀ fun a => lane_acc ((hm a.w a.g).finish a.t)
  have hβ : ∀ c, ∃ β, Latest (hostByte D) W.evs T c now β := h.log.cur
  let β : Cell → Nat := fun c => (hβ c).choose
  let R : D.Runs := ⟨W.tr, W.sites, W.st, hostOut D β⟩
  have barriers_ : ∀ a : Inv D, wgBarriers (W.tr a.w a.g) a.tid = (W.sites a.w a.g).length := by
    intro a
    rw [← h.count a, World.evs, List.countP_map, ofThread, List.countP_filter, wgBarriers]
    apply List.countP_congr
    intro e _
    simp only [Function.comp, isWg_erase, Bool.and_comm]
  obtain ⟨ex, h1, h2, h3, h4⟩ := Log.consistent (R := R) (T := T) (now := now) (β := β) h.log (fun c => (hβ c).choose_spec) rfl
    h.legal hs.buffers hs.distinct (fun w g => by
      obtain ⟨s, h5, -⟩ := (h.run w g).mono (lockstep_weakensTo SSO) (h.ub w g)
      exact ⟨s, h5.exec⟩)
    (fun w g g' t t' _ _ => (barriers_ ⟨w, g, t⟩).trans ((congrArg List.length (h.sync w g g')).trans (barriers_ ⟨w, g', t'⟩).symm))
  have he : VulkanDispatchExec Lockstep D R ex := {
    run := h.run
    done := fun w g => ⟨fun t => hend ⟨w, g, t⟩, h.ub w g⟩
    aligned := h.sync
    together := fun w g t _ => barriers_ ⟨w, g, t⟩
    events := h1.events, refs := h1.refs, layout := h1.layout, ssw := h1.ssw, chains := h2
    init := fun b hb hp i v hv t => by
      rw [h3]
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', startByte_eq hs.distinct hb hp hv t]
      exact Nat.mod_eq_of_lt v.isLt
    consistent := h4 }
  obtain ⟨R', -, -, -, -, h5⟩ := vulkanDispatch_mono (lockstep_weakensTo pol) he
  exact ⟨R', ex, h5⟩

end

/-- **A certified dispatch has an execution** under every subgroup model, so its theorems are not vacuous. -/
theorem Certified.inhabited {M : Mem} {dec : Inv D → Results}
    {part : Fin D.numWg → Fin D.sgPerWg → Dyn × Nat → Fin D.sgSize → Bool} {O : Ownership D} (h : Certified D M dec part O)
    {σ : Fin D.numWg → List (Dyn × Nat)} (hs : Scheduled D M dec σ) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol D R ex := exists_exec hs h.extent h.meets pol

/-- `Scheduled.barriers` from the rows of one run: the others end at the same step. -/
theorem barriers_of_rows {prog : Prog} {M : Mem} {dec : Results} {o : Nat → Oracle} {th : Thread} {K K' : Nat}
    {es es' : List LaneEvent} {l l' : List ((Dyn × Nat) × Nat)} (h : laneRows prog M dec o K th = some (false, es, l))
    (h' : laneRows prog M dec o K' th = some (false, es', l')) : barriersOf prog l' = barriersOf prog l := by
  obtain ⟨⟨t, h1, h2⟩, -⟩ := laneRows_spec h
  obtain ⟨⟨t', h3, h4⟩, -⟩ := laneRows_spec h'
  rcases laneN_final h1 h2 h3 with h5 | ⟨rfl, -⟩
  · rw [h4] at h5; cases h5.2
  · rw [h] at h'; cases h'; rfl

/-- Programs of plain instructions have no barriers to come to. -/
theorem Separate.inhabited {c : Cells} {q : Inv D → Nat → Bool} {G : Inv D → Cells} (h : Separate D c q G)
    (hs : steady D.prog = true) (pol : SimtStepPolicy) : ∃ R ex, VulkanDispatchExec pol D R ex :=
  h.certified.inhabited (σ := fun _ => []) ⟨.of_prog hs, by rw [h.mem]; rfl, h.distinct, fun a o K es l hr => by
    have key : ∀ x ∈ l, False := by
      rintro ⟨x, k⟩ hx
      simp only [laneRows, Option.map_eq_some_iff, Prod.mk.injEq] at hr
      obtain ⟨r, h1, -, -, rfl⟩ := hr
      exact no_meeting h.plain x (((laneTrail_spec h1).2 x k).1 (List.mem_reverse.mp hx)).2.1
    cases l with
    | nil => rfl
    | cons x l => exact (key x (by simp)).elim⟩ pol

#leanspv_verify_axioms laneF_emits
#leanspv_verify_axioms Good.progress
#leanspv_verify_axioms Certified.inhabited
#leanspv_verify_axioms Separate.inhabited

end LeanSpv.Verify
