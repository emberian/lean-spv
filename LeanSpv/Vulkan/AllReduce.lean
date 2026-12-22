import LeanSpv.Vulkan.LaneRun
import LeanSpv.Vulkan.Confluence

/-!
# A cross-subgroup sum, proved for every execution (`LeanSpv.Vulkan.AllReduce`)

`tests/shaders/all_reduce.comp`, compiled by `glslangValidator` and lifted by `LeanSpv.Lift`: a workgroup of
eight invocations in two subgroups of four computes the sum of eight inputs in three rounds, exchanging
partial sums through shared memory. In round `r` invocation `i` reads the partial sum of `i ^ 2^r`; in the
last round that is an invocation of the other subgroup, so correctness needs the barriers to synchronize
across subgroups.

* `allReduce_safe`: no undefined behaviour under any subgroup model;
* `allReduce_correct`: every consistent execution is race-free, and the host reads the exact sum.
-/

namespace LeanSpv.Vulkan.AllReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Memory.Exec

/-! ## The program, as the lifter gives it -/

def plain : Access := {}
/-- Loads and stores of `shared` variables. -/
def ldsR : Access := { scope := .workgroup, sem := .makeVisible }
def ldsW : Access := { scope := .workgroup, sem := .makeAvailable }

/-- `barrier()`: `AcquireRelease | WorkgroupMemory`. -/
def bar : Instr := .controlBarrier .workgroup .workgroup ⟨264⟩

def prog : Prog := ⟨[
  { label := 73, term := .branch 75, body := [.variable 10 .private_ .u32 1, .store 10 74 plain] },
  { label := 75, term := .return_, body := [
      .variable 76 .function .u32 1, .variable 77 .function .u32 1, .load 78 10 plain, .store 76 78 plain,
      -- slot[i] = a = x[i]
      .load 79 76 plain, .ptrChain 80 16 0 [⟨79, 4, none⟩], .load 81 80 plain, .store 77 81 plain,
      .load 82 76 plain, .load 83 77 plain, .ptrChain 84 26 0 [⟨82, 4, some 24⟩], .store 84 83 ldsW,
      bar,
      -- slot[8 + i] = a += slot[i ^ 1]
      .load 85 76 plain, .bin 86 .bitwiseXor 85 34, .ptrChain 87 26 0 [⟨86, 4, some 24⟩], .load 88 87 ldsR,
      .load 89 77 plain, .bin 90 .iAdd 89 88, .store 77 90 plain, .load 91 76 plain, .bin 92 .iAdd 40 91,
      .load 93 77 plain, .ptrChain 94 26 0 [⟨92, 4, some 24⟩], .store 94 93 ldsW,
      bar,
      -- slot[16 + i] = a += slot[8 + (i ^ 2)]
      .load 95 76 plain, .bin 96 .bitwiseXor 95 31, .bin 97 .iAdd 40 96, .ptrChain 98 26 0 [⟨97, 4, some 24⟩],
      .load 99 98 ldsR, .load 100 77 plain, .bin 101 .iAdd 100 99, .store 77 101 plain, .load 102 76 plain,
      .bin 103 .iAdd 52 102, .load 104 77 plain, .ptrChain 105 26 0 [⟨103, 4, some 24⟩], .store 105 104 ldsW,
      bar,
      -- sum[i] = a + slot[16 + (i ^ 4)]
      .load 106 76 plain, .load 107 77 plain, .load 108 76 plain, .bin 109 .bitwiseXor 108 64,
      .bin 110 .iAdd 52 109, .ptrChain 111 26 0 [⟨110, 4, some 24⟩], .load 112 111 ldsR,
      .bin 113 .iAdd 107 112, .ptrChain 114 60 0 [⟨106, 4, none⟩], .store 114 113 plain] }]⟩

def consts : List (Id × Value) := [
  (18, .scalar (.u32 0)), (23, .scalar (.u32 24)), (31, .scalar (.u32 2)), (32, .scalar (.u32 264)),
  (34, .scalar (.u32 1)), (40, .scalar (.u32 8)), (52, .scalar (.u32 16)), (64, .scalar (.u32 4)),
  (72, .comp [.u32 8, .u32 1, .u32 1]), (16, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)),
  (26, .scalar (.ptr ⟨.workgroup, 26, 0, .u32⟩)), (60, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]

/-- Two subgroups of four; register 74 is `gl_LocalInvocationIndex`. -/
def dispatch (x : Fin 8 → UInt32) : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 2
  sgSize := 4
  regs _ g t := (74, .scalar (.u32 (BitVec.ofNat 32 (g * 4 + t.val)))) :: consts
  mem := [
    .ofWords .storageBuffer 0 .u32 (List.ofFn fun i => some ((x i).toBitVec.setWidth 64)),
    .ofWords .workgroup 26 .u32 (List.replicate 24 none),
    .ofWords .storageBuffer 1 .u32 (List.replicate 8 (some 0))]

/-! ## One lane -/

/-- What a 32-bit load makes of an oracle value. -/
def lo (v : BitVec 64) : BitVec 32 := ((v.setWidth 32).setWidth 64).setWidth 32

/-- The partial sum after round `r`, from the values loaded in each round. -/
def acc (v : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => v 0
  | r + 1 => acc v r + v (r + 1)

def inAt (k : Nat) : MemLoc := ⟨.storageBuffer, 0, 4 * k⟩
def slotAt (k : Nat) : MemLoc := ⟨.workgroup, 26, 4 * k⟩
def outAt (k : Nat) : MemLoc := ⟨.storageBuffer, 1, 4 * k⟩
def word (v : BitVec 32) : UInt64 := ⟨v.setWidth 64⟩

/-- The events of invocation `i`, whose four shared loads read `rd` and whose stores write `wr`. -/
def evsWith (i : Nat) (rd : Nat → UInt64) (wr : Nat → BitVec 32) : List LaneEvent := [
  ⟨.read (inAt i) 4 (rd 0) false, .queueFamily, .none, false⟩,
  ⟨.write (slotAt i) 4 (word (wr 0)) false, .workgroup, .makeAvailable, false⟩,
  ⟨.controlBarrier 0 .workgroup, .workgroup, ⟨264⟩, false⟩,
  ⟨.read (slotAt (i ^^^ 1)) 4 (rd 1) false, .workgroup, .makeVisible, false⟩,
  ⟨.write (slotAt (8 + i)) 4 (word (wr 1)) false, .workgroup, .makeAvailable, false⟩,
  ⟨.controlBarrier 0 .workgroup, .workgroup, ⟨264⟩, false⟩,
  ⟨.read (slotAt (8 + (i ^^^ 2))) 4 (rd 2) false, .workgroup, .makeVisible, false⟩,
  ⟨.write (slotAt (16 + i)) 4 (word (wr 2)) false, .workgroup, .makeAvailable, false⟩,
  ⟨.controlBarrier 0 .workgroup, .workgroup, ⟨264⟩, false⟩,
  ⟨.read (slotAt (16 + (i ^^^ 4))) 4 (rd 3) false, .workgroup, .makeVisible, false⟩,
  ⟨.write (outAt i) 4 (word (wr 3)) false, .queueFamily, .none, false⟩]

/-- The events, given the values `v` the loads return. -/
def evs (i : Nat) (v : Nat → BitVec 32) : List LaneEvent := evsWith i (fun r => word (v r)) (acc v)

/-- Memory of the right extent. -/
def mem₀ : Mem := (dispatch fun _ => 0).mem

theorem mem_shape (x : Fin 8 → UInt32) : SameShape (dispatch x).mem mem₀ := by
  simp only [SameShape, mem₀, dispatch, bufShape, Buffer.ofWords, flatMap_elemBytes_length, List.map_cons,
    List.map_nil, List.length_ofFn]

/-- The values the four loads return, which are steps 11, 21, 35 and 51. -/
def raw (o : Nat → Oracle) (r : Nat) : BitVec 64 := BitVec.ofNat 64 (o ([11, 21, 35, 51][r]?.getD 0))
def vals (o : Nat → Oracle) (r : Nat) : BitVec 32 := lo (raw o r)

/-- A value after a store and a load. -/
def trip (v : BitVec 32) : BitVec 32 := (ofLeBytes (leBytes 4 (v.setWidth 64))).setWidth 32

/-- `acc` with the round trips through the memory of the variable `a`. -/
def stored (v : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => trip (v 0)
  | 1 => trip (stored v 0 + v 1)
  | 2 => trip (stored v 1 + v 2)
  | r + 3 => stored v (r + 2) + v (r + 3)

theorem roundTrip (v : BitVec 32) : trip v = v := by
  have h : ofLeBytes (leBytes 4 (v.setWidth 64)) = v.setWidth 64 :=
    (ofLeBytes_leBytes .u32 _).trans (ElemTy.trunc_u32 v)
  rw [trip, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem stored_eq (v : Nat → BitVec 32) : stored v = acc v := by
  funext r
  induction r with
  | zero => exact roundTrip _
  | succ r ih =>
    match r, ih with
    | 0, ih | 1, ih => simp only [stored, roundTrip, acc]
    | r + 2, ih => simp only [stored, acc, ih]

theorem rd_eq (o : Nat → Oracle) :
    (fun r => UInt64.ofBitVec (((raw o r).setWidth 32).setWidth 64)) = fun r => word (vals o r) := by
  funext r
  simp only [word, vals, lo, UInt64.ofBitVec.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The initial state of a lane. -/
def lane₀ (i : Nat) : Thread :=
  { dyn := .entry 73, regs := (74, .scalar (.u32 (BitVec.ofNat 32 i))) :: consts }

/-- **The symbolic run of one invocation**: 56 steps, whatever its loads return. -/
theorem lane_run : ∀ (i : Fin 8) (o : Nat → Oracle),
    (laneN prog mem₀ o 56 (lane₀ i.val)).map (fun r => (r.1.running, r.2)) =
      some (false, evs i.val (vals o)) := by
  intro i o
  unfold evs
  rw [← rd_eq, ← stored_eq]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => kernel_rfl

theorem lane_ends (i : Fin 8) (o : Nat → Oracle) :
    ∃ r, laneN prog mem₀ o 56 (lane₀ i.val) = some r ∧ r.1.running = false ∧ r.2 = evs i.val (vals o) := by
  have h := lane_run i o
  cases hr : laneN prog mem₀ o 56 (lane₀ i.val) with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨r, rfl, h.1, h.2⟩

/-- The program points an invocation passes. -/
def points : List (Dyn × Nat) := ((laneRows prog mem₀ (fun _ => 0) 56 (lane₀ 0)).map (·.2)).getD []

/-- All invocations pass the same ones, whatever their loads return. -/
theorem lane_points : ∀ (i : Fin 8) (o : Nat → Oracle),
    (laneRows prog mem₀ o 56 (lane₀ i.val)).map (·.2) = some points := by
  intro i o
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => kernel_rfl

/-- Invocation index from subgroup and lane. -/
def idx (g : Fin 2) (t : Fin 4) : Fin 8 := ⟨g.val * 4 + t.val, by omega⟩

variable {x : Fin 8 → UInt32}

theorem start_lane (g : Fin 2) (t : Fin 4) :
    ((dispatch x).start 0 g.val).core.threads t = lane₀ (idx g t).val := rfl

theorem only_barriers : onlyBarriers prog = true := by decide

/-- **No undefined behaviour**, under any subgroup model, whatever other subgroups and the memory model make
the loads return. -/
theorem allReduce_safe (pol : SimtStepPolicy) (x : Fin 8 → UInt32) (g : Fin 2) :
    Safe pol ((dispatch x).env 0 g.val) prog ((dispatch x).start 0 g.val) :=
  free_safe (row := fun k => points[k]?.getD (.entry 0, 0)) only_barriers rfl (mem_shape x) rfl
    (fun t o => by
      obtain ⟨r, h1, h2, -⟩ := lane_ends (idx g t) o
      exact ⟨r, h1, h2⟩)
    (fun t o k r hk hr => by
      have h := lane_points (idx g t) o
      rw [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, hp⟩ := h
      have := (laneRows_spec ha).2.2 k hk r hr
      rw [← hp, this]; rfl) pol

/-! ## All events of an execution -/

/-- Invocation `i` as a thread of the memory model. -/
def tid (i : Fin 8) : ThreadId := ⟨0, 0, i.val / 4, i.val % 4⟩

theorem tid_eq {i j : Fin 8} (h : tid i = tid j) : i = j := by
  simp only [tid, ThreadId.mk.injEq, true_and] at h
  apply Fin.ext; omega

theorem tid_idx (g : Fin 2) (t : Fin 4) : ((dispatch x).env 0 g.val).tid t.val = tid (idx g t) := by
  simp only [Env.tid, Dispatch.env, dispatch, tid, idx, ThreadId.mk.injEq, true_and]
  omega

/-- The traces of the invocations, for the values `v i r` that invocation `i` loads in round `r`. -/
def Traces (R : (dispatch x).Runs) (v : Fin 8 → Nat → BitVec 32) : Prop := ∀ (g : Fin 2) (t : Fin 4),
  (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t))).map erase = evs (idx g t) (v (idx g t)) ∧
  (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t))).map (·.poIndex) = List.range' 0 11

theorem traces {pol : SimtStepPolicy} {R : (dispatch x).Runs} {ex : Memory.Exec}
    (h : VulkanDispatchExec pol (dispatch x) R ex) : ∃ v, Traces R v := by
  obtain ⟨R', h1, -, -, -, h'⟩ := vulkanDispatch_sso h
  have key : ∀ (g : Fin 2) (t : Fin 4), ∃ v,
      (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t))).map erase = evs (idx g t) v ∧
      (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t))).map (·.poIndex) = List.range' 0 11 := by
    intro g t
    have hx := (h'.run (0 : Fin 1) g).exec
    have hd := h'.done (0 : Fin 1) g
    obtain ⟨o, k, hk⟩ := (free_lanes only_barriers rfl hx (mem_shape x) hd.2).lane t
    have hs : ((dispatch x).start (0 : Fin 1).val g.val).core.threads t = lane₀ (idx g t).val := rfl
    rw [hs] at hk
    have hf := laneN_final (fun o => let ⟨r, h1, h2, _⟩ := lane_ends (idx g t) o; ⟨r, h1, h2⟩) hk
    rcases hf with ⟨-, hr⟩ | ⟨rfl, -⟩
    · rw [hd.1 t] at hr; cases hr
    · obtain ⟨r, h2, -, h3⟩ := lane_ends (idx g t) o
      rw [h2] at hk
      cases hk
      have ht : ((dispatch x).env (0 : Fin 1).val g.val).tid t.val = tid (idx g t) := tid_idx g t
      rw [h1, ht] at h3
      refine ⟨vals o, h3, ?_⟩
      have hp := (trace_po hx t).2.1
      rw [h1, ht, hs] at hp
      have hl := congrArg List.length hp
      have hl' := congrArg List.length h3
      simp only [List.length_map, List.length_range'] at hl hl'
      rw [hp, ← hl, hl']
      rfl
  have hv : ∀ i : Fin 8, ∃ v, ∀ (g : Fin 2) (t : Fin 4), idx g t = i →
      (ofThread (R.trace (0 : Fin 1) g) (tid i)).map erase = evs i v ∧
      (ofThread (R.trace (0 : Fin 1) g) (tid i)).map (·.poIndex) = List.range' 0 11 := by
    intro i
    obtain ⟨v, hv⟩ := key ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
    refine ⟨v, fun g t h => ?_⟩
    subst h
    have e1 : (⟨(idx g t).val / 4, by omega⟩ : Fin 2) = g := by apply Fin.ext; simp only [idx]; omega
    have e2 : (⟨(idx g t).val % 4, by omega⟩ : Fin 4) = t := by apply Fin.ext; simp only [idx]; omega
    rwa [e1, e2] at hv
  exact ⟨fun i => Classical.choose (hv i), fun g t => Classical.choose_spec (hv (idx g t)) g t rfl⟩

/-- The access event `p` of invocation `i` makes: is it a write, to which buffer, at which index. -/
def access (i : Fin 8) : Fin 11 → Option (Bool × Fin 3 × Nat)
  | 0 => some (false, 0, i)
  | 1 => some (true, 1, i)
  | 3 => some (false, 1, i.val ^^^ 1)
  | 4 => some (true, 1, 8 + i)
  | 6 => some (false, 1, 8 + (i.val ^^^ 2))
  | 7 => some (true, 1, 16 + i)
  | 9 => some (false, 1, 16 + (i.val ^^^ 4))
  | 10 => some (true, 2, i)
  | _ => none

/-- The value it reads or writes. -/
def value (v : Nat → BitVec 32) : Fin 11 → BitVec 32
  | 0 => v 0 | 1 => acc v 0 | 3 => v 1 | 4 => acc v 1 | 6 => v 2 | 7 => acc v 2 | 9 => v 3
  | _ => acc v 3

def bufLoc : Fin 3 → Nat → MemLoc
  | 0 => inAt
  | 1 => slotAt
  | 2 => outAt

def accessKind (w : Bool) (l : MemLoc) (v : BitVec 32) : EventKind :=
  if w then .write l 4 (word v) false else .read l 4 (word v) false

theorem evs_get (i : Fin 8) (v : Nat → BitVec 32) (p : Fin 11) : (evs i v)[p.val]? =
    some (match access i p with
      | some (w, b, k) => ⟨accessKind w (bufLoc b k) (value v p), if b = 1 then .workgroup else .queueFamily,
          if b = 1 then if w then .makeAvailable else .makeVisible else .none, false⟩
      | none => ⟨.controlBarrier 0 .workgroup, .workgroup, ⟨264⟩, false⟩) := by
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl

/-- Event `n` of the graph is event `p` of invocation `i`. -/
structure Ev (R : (dispatch x).Runs) (ex : Memory.Exec) (v : Fin 8 → Nat → BitVec 32) (n : Nat)
    (i : Fin 8) (p : Fin 11) : Prop where
  shader : (dispatch x).IsShader R n
  lt : n < ex.size
  thread : (ex.ev n).thread = tid i
  po : (ex.ev n).poIndex = p
  stage : (dispatch x).stage R n = p.val / 3 + 1
  priv : (ex.ev n).isPriv = false
  none : access i p = none → (ex.ev n).isAccess = false
  kind : ∀ {w b k}, access i p = some (w, b, k) → (ex.ev n).kind = accessKind w (bufLoc b k) (value (v i) p)
  slot : ∀ {w k}, access i p = some (w, 1, k) →
    (ex.ev n).memScope = .workgroup ∧ (ex.ev n).memSem = if w then .makeAvailable else .makeVisible

theorem eraseKind_eq {k k' : EventKind} (h : eraseKind k = k') (hn : ∀ s, k' ≠ .controlBarrier 0 s) :
    k = k' := by
  cases k <;> first | exact h | exact absurd h.symm (hn _)

theorem isWg_erase (e : Emit) : isWgBarrier (erase e).kind = isWgBarrier e.kind := by
  obtain ⟨_, _, k, _, _, _⟩ := e
  cases k <;> try rfl
  rename_i d s; cases s <;> rfl

theorem countP_zip {α β : Type} (f : α → β) (g : α → Nat) (q : β → Nat → Bool) (l : List α) :
    l.countP (fun a => q (f a) (g a)) = ((l.map f).zip (l.map g)).countP fun p => q p.1 p.2 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.countP_cons, ih]

section
variable {R : (dispatch x).Runs} {ex : Memory.Exec} {v : Fin 8 → Nat → BitVec 32}

theorem event_at (hv : Traces R v) {g : Fin 2} {t : Fin 4} {e : Emit} (he : e ∈ R.trace (0 : Fin 1) g)
    (ht : e.thread = tid (idx g t)) : ∃ p : Fin 11, (evs (idx g t) (v (idx g t)))[p.val]? = some (erase e) ∧
      e.poIndex = p ∧ Dispatch.ordinal (R.trace (0 : Fin 1) g) e = p.val / 3 := by
  obtain ⟨h1, h2⟩ := hv g t
  have hm : e ∈ ofThread (R.trace (0 : Fin 1) g) (tid (idx g t)) := by simp [ofThread, he, ht]
  have hlen := congrArg List.length h2
  simp only [List.length_map, List.length_range'] at hlen
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hm
  have hp' : p < 11 := by omega
  have g1 : (evs (idx g t) (v (idx g t)))[p]? = some (erase (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t)))[p]) := by
    rw [← h1]; simp [hp]
  have g2 : (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t)))[p].poIndex = p := by
    have := congrArg (·[p]?) h2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some] at this
    rw [List.getElem?_range' hp'] at this
    simpa using this
  refine ⟨⟨p, hp'⟩, g1, g2, ?_⟩
  unfold Dispatch.ordinal
  have hc : ∀ θ q, (R.trace (0 : Fin 1) g).countP (fun y => y.thread == θ && isWgBarrier y.kind &&
      decide (y.poIndex < q)) = (ofThread (R.trace (0 : Fin 1) g) θ).countP
        fun y => isWgBarrier (erase y).kind && decide (y.poIndex < q) := by
    intro θ q
    unfold ofThread
    rw [List.countP_filter]
    apply List.countP_congr
    intro y _
    rw [isWg_erase]
    cases y.thread == θ <;> cases isWgBarrier y.kind <;> cases decide (y.poIndex < q) <;> simp
  rw [ht, g2, hc, countP_zip erase (·.poIndex) (fun a b => isWgBarrier a.kind && decide (b < p)), h1, h2]
  have key : ∀ (i : Nat) (w : Nat → BitVec 32) (p : Fin 11), ((evs i w).zip (List.range' 0 11)).countP
      (fun y => isWgBarrier y.1.kind && decide (y.2 < p.val)) = p.val / 3 := by
    intro i w p
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  exact key _ _ ⟨p, hp'⟩

variable (h : Staged (dispatch x) R ex) (hv : Traces R v)
include h hv

omit h hv in
theorem ev_mk {n : Nat} {g : Fin 2} {t : Fin 4} {e : Emit} (hn : (dispatch x).IsShader R n)
    (he : ShaderEvent (dispatch x) R ex n (0 : Fin 1) g e) (ht : e.thread = tid (idx g t)) {p : Fin 11}
    (h1 : (evs (idx g t) (v (idx g t)))[p.val]? = some (erase e)) (h2 : e.poIndex = p)
    (h3 : Dispatch.ordinal (R.trace (0 : Fin 1) g) e = p.val / 3) : Ev R ex v n (idx g t) p := by
  have hs := renumber_same (R.trace (0 : Fin 1) g) e
  have hsc : (ex.ev n).memScope = (erase e).scope := by rw [he.ev]; exact hs.2.2.1
  have hsm : (ex.ev n).memSem = (erase e).sem := by rw [he.ev]; exact hs.2.2.2.1
  rw [evs_get, Option.some.injEq] at h1
  have hpr : (ex.ev n).isPriv = (erase e).isPriv := by
    rw [he.ev]; simp only [asEvent, Dispatch.renumber]; split <;> rfl
  refine ⟨hn, he.lt, he.thread.trans ht, he.po.trans h2, by rw [he.stage, h3], ?_, ?_, ?_, ?_⟩
  · rw [hpr, ← h1]; split <;> rfl
  · intro ha
    rw [ha] at h1
    have hw : isWgBarrier e.kind = true := by rw [← isWg_erase, ← h1]; rfl
    have : (ex.ev n).kind = .controlBarrier (Dispatch.ordinal (R.trace (0 : Fin 1) g) e) .workgroup := by
      rw [he.ev]; exact hs.2.2.2.2.2 hw
    simp [MemEvent.isAccess, MemEvent.isR, MemEvent.isW, this]
  · intro w b k ha
    rw [ha] at h1
    have hk : eraseKind e.kind = accessKind w (bufLoc b k) (value (v (idx g t)) p) := (congrArg (·.kind) h1).symm
    have hk' := eraseKind_eq hk (by intro s; unfold accessKind; split <;> simp)
    have hw : isWgBarrier e.kind = false := by rw [hk']; unfold accessKind; split <;> rfl
    rw [he.ev]
    exact (hs.2.2.2.2.1 hw).trans hk'
  · intro w k ha
    rw [ha] at h1
    rw [hsc, hsm, ← h1]
    exact ⟨rfl, rfl⟩

/-- Every shader event is one of the 88 events of the table, … -/
theorem ev_of_shader {n : Nat} (hn : (dispatch x).IsShader R n) : ∃ i p, Ev R ex v n i p := by
  obtain ⟨w, g, e, he⟩ := shaderEvent h.events hn
  obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨t, ht, -⟩ := h.lane he
  have ht' : e.thread = tid (idx g t) := ht.trans (tid_idx g t)
  obtain ⟨p, h1, h2, h3⟩ := event_at hv he.mem ht'
  exact ⟨_, p, ev_mk hn he ht' h1 h2 h3⟩

/-- … and all of these occur. -/
theorem ev_exists (i : Fin 8) (p : Fin 11) : ∃ n, Ev R ex v n i p := by
  obtain ⟨g, t, rfl⟩ : ∃ g t, i = idx g t := ⟨⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩, by
    apply Fin.ext; simp only [idx]; omega⟩
  obtain ⟨-, h2⟩ := hv g t
  have hlen := congrArg List.length h2
  simp only [List.length_map, List.length_range'] at hlen
  have hp : p.val < (ofThread (R.trace (0 : Fin 1) g) (tid (idx g t))).length := by omega
  have hm := List.getElem_mem hp
  simp only [ofThread, List.mem_filter, beq_iff_eq] at hm
  obtain ⟨q, h3, h4, h5⟩ := event_at hv hm.1 hm.2
  have hq : q = p := by
    have := congrArg (·[p.val]?) h2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some] at this
    rw [List.getElem?_range' p.isLt] at this
    apply Fin.ext
    rw [← h4]
    simpa [ofThread] using this
  subst hq
  obtain ⟨n, hn, he⟩ := shaderEvent_of_mem h.events hm.1
  exact ⟨n, ev_mk hn he hm.2 h3 h4 h5⟩

omit hv in
/-- An event is determined by its invocation and number. -/
theorem ev_unique {n m : Nat} {i : Fin 8} {p : Fin 11} (hn : Ev R ex v n i p) (hm : Ev R ex v m i p) :
    n = m := Classical.byContradiction fun hne => by
  rcases po_total h.consistent.wf (sthd_iff.2 ⟨hn.lt, hm.lt, hn.thread.trans hm.thread.symm⟩) hne with hp | hp
  · have := (po_iff.1 hp).2.2.2; rw [hn.po, hm.po] at this; omega
  · have := (po_iff.1 hp).2.2.2; rw [hn.po, hm.po] at this; omega

end

/-! ## Conflicts, by inspection of the table -/

/-- Invocations conflict on shared words only, and never in one epoch. -/
theorem conflicts : ∀ (i j : Fin 8) (p q : Fin 11), (match access i p, access j q with
    | some (w, b, k), some (w', b', k') =>
      !(b == b' && k == k' && (w || w') && i != j) || (b == 1 && p.val / 3 != q.val / 3)
    | _, _ => true) = true := by decide +kernel

/-- No word is written twice, and the inputs are not written. -/
theorem writers : ∀ (i j : Fin 8) (p q : Fin 11), (match access i p, access j q with
    | some (true, b, k), some (true, b', k') => !(b == b' && k == k') || (i == j && p == q)
    | _, _ => true) = true := by decide +kernel

theorem inputs_kept : ∀ (i : Fin 8) (p : Fin 11), (match access i p with
    | some (true, b, _) => b != 0
    | _ => true) = true := by decide +kernel

theorem accessKind_facts {e : MemEvent} {w : Bool} {l : MemLoc} {u : BitVec 32} (h : e.kind = accessKind w l u) :
    e.loc = l ∧ e.width = 4 ∧ e.isAccess = true ∧ e.isW = w ∧ e.isR = !w := by
  cases w <;> simp [accessKind] at h <;>
    simp [MemEvent.loc, MemEvent.width, MemEvent.isAccess, MemEvent.isR, MemEvent.isW, h]

theorem bufLoc_overlap {b b' : Fin 3} {k k' a : Nat} (h1 : (bufLoc b k).storageClass = (bufLoc b' k').storageClass)
    (h2 : (bufLoc b k).binding = (bufLoc b' k').binding) (h3 : (bufLoc b k).byteAddr ≤ a)
    (h4 : a < (bufLoc b k).byteAddr + 4) (h5 : (bufLoc b' k').byteAddr ≤ a)
    (h6 : a < (bufLoc b' k').byteAddr + 4) : b = b' ∧ k = k' := by
  match b, b' with
  | 0, 0 | 1, 1 | 2, 2 => simp only [bufLoc, inAt, slotAt, outAt] at *; exact ⟨trivial, by omega⟩
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [bufLoc, inAt, slotAt, outAt] at h1 h2

/-- Accesses to words of the three buffers overlap only if they are to the same word. -/
theorem same_word {ex : Memory.Exec} (hl : ex.layout = .distinct) {n m : Nat} {b b' : Fin 3} {k k' : Nat}
    (hs : ex.sloc n m) (h1 : (ex.ev n).loc = bufLoc b k ∧ (ex.ev n).width = 4)
    (h2 : (ex.ev m).loc = bufLoc b' k' ∧ (ex.ev m).width = 4) : b = b' ∧ k = k' := by
  obtain ⟨hsc, hb, a, t1, t2⟩ := sloc_distinct hl hs
  rw [h1.1] at hsc hb t1
  rw [h1.2] at t1
  rw [h2.1] at hsc hb t2
  rw [h2.2] at t2
  exact bufLoc_overlap hsc hb t1.1 t1.2 t2.1 t2.2

theorem word_inj {a b : BitVec 32} (h : word a = word b) : a = b := by
  simp only [word, UInt64.ofBitVec.injEq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  apply BitVec.eq_of_toNat_eq
  omega

section
variable {R : (dispatch x).Runs} {ex : Memory.Exec} {v : Fin 8 → Nat → BitVec 32}

theorem Ev.disjoint (h : Staged (dispatch x) R ex) (hv : Traces R v) : EpochDisjoint (dispatch x) R ex := by
  intro n m hn hm hs hc ht
  obtain ⟨i, p, E⟩ := ev_of_shader h hv hn
  obtain ⟨j, q, F⟩ := ev_of_shader h hv hm
  have hrw := sloc_rw hs
  have hij : i ≠ j := fun e => ht (by rw [E.thread, F.thread, e])
  cases ha : access i p with
  | none => exact absurd ((E.none ha).symm.trans hrw.1.2) (by decide)
  | some a =>
    cases hb : access j q with
    | none => exact absurd ((F.none hb).symm.trans hrw.2.2) (by decide)
    | some a' =>
      obtain ⟨w, b, k⟩ := a
      obtain ⟨w', b', k'⟩ := a'
      have f1 := accessKind_facts (E.kind ha)
      have f2 := accessKind_facts (F.kind hb)
      obtain ⟨rfl, rfl⟩ := same_word h.layout hs ⟨f1.1, f1.2.1⟩ ⟨f2.1, f2.2.1⟩
      have hx := conflicts i j p q
      rw [ha, hb] at hx
      have hww : (w || w') = true := by
        rcases hc with hc | hc
        · simp [f1.2.2.2.1.symm.trans hc.2]
        · simp [f2.2.2.2.1.symm.trans hc.2]
      simp only [beq_self_eq_true, Bool.true_and, hww, (bne_iff_ne (a := i) (b := j)).mpr hij,
        Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hx
      obtain ⟨rfl, hx⟩ := hx
      have hsl := E.slot ha
      have hloc : (ex.ev n).loc.storageClass = .workgroup := by rw [f1.1]; rfl
      refine ⟨⟨⟨E.lt, ?_⟩, ⟨.workgroup, ⟨E.lt, ?_⟩,
        show allInstrs prog (Instr.barrierHas .workgroupMemory) = true by decide⟩, fun hW => .inl ⟨?_, ?_⟩, fun hR => .inl ⟨?_, ?_⟩⟩,
        ?_, ?_⟩
      · simp [MemEvent.isNONPRIV, f1.2.2.1, E.priv, hloc, StorageClass.isInvocationPrivate]
      · simp [f1.2.2.1, MemEvent.semClass?, hloc, SemClass.ofStorage?]
      · obtain rfl : w = true := f1.2.2.2.1.symm.trans hW.2
        exact .inl ⟨E.lt, by simp [MemEvent.isAV, f1.2.2.2.1, hsl.2,
          show MemSemMask.hasAv .makeAvailable = true by decide]⟩
      · exact .inr ⟨E.lt, by simp [hsl.1]⟩
      · obtain rfl : w = false := by simpa using f1.2.2.2.2.symm.trans hR.2
        exact .inl ⟨E.lt, by simp [MemEvent.isVIS, f1.2.2.2.2, hsl.2,
          show MemSemMask.hasVis .makeVisible = true by decide]⟩
      · exact .inr ⟨E.lt, by simp [hsl.1]⟩
      · rw [swg_iff, E.thread, F.thread]; exact ⟨E.lt, F.lt, rfl, rfl⟩
      · rw [E.stage, F.stage]; omega

/-! ## Host events -/

theorem host_cells : (dispatch x).cells =
    (List.finRange 8).map (fun i : Fin 8 => (inAt i.val, 4, some (word (x i).toBitVec))) ++
      (List.finRange 8).map fun i : Fin 8 => (outAt i.val, 4, some (word 0)) := by
  have h : (dispatch x).cells =
      (elements .u32 (Buffer.ofWords .storageBuffer 0 .u32 (List.ofFn fun i : Fin 8 =>
        some ((x i).toBitVec.setWidth 64))).bytes).map (fun (o, c) => (⟨.storageBuffer, 0, o⟩, 4, c)) ++
      ((elements .u32 (Buffer.ofWords .storageBuffer 1 .u32 (List.replicate 8 (some 0))).bytes).map
        (fun (o, c) => (⟨.storageBuffer, 1, o⟩, 4, c)) ++ []) := rfl
  rw [h, elements_ofWords, elements_ofWords]
  · kernel_rfl
  · intro v hv
    simp only [List.mem_replicate, Option.some.injEq] at hv
    rw [hv.2]; decide
  · intro v hv
    simp only [List.mem_ofFn, Option.some.injEq] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ElemTy.trunc_u32 _

theorem hostWrites_eq : (dispatch x).hostWrites =
    (List.finRange 8).map (fun i => .write (inAt i) 4 (word (x i).toBitVec) false) ++
      (List.finRange 8).map fun i => .write (outAt i) 4 (word 0) false := by
  unfold Dispatch.hostWrites
  rw [host_cells]; kernel_rfl

theorem cells_eq : (dispatch x).cells.map (fun c => (c.1, c.2.1)) =
    (List.finRange 8).map (fun i => (inAt i.val, 4)) ++ (List.finRange 8).map fun i => (outAt i.val, 4) := by
  rw [host_cells]; kernel_rfl

theorem pre_len : (dispatch x).pre.length = 18 := by rw [Dispatch.pre_length, hostWrites_eq]; rfl

/-- The writes of an execution: 8 of the host to each buffer, and those of the table. -/
theorem write_cases (h : Staged (dispatch x) R ex) (hv : Traces R v) {n : Nat} (hW : ex.W n) :
    (∃ i : Fin 8, n = i.val ∧ (ex.ev n).kind = accessKind true (bufLoc 0 i) (x i).toBitVec) ∨
    (∃ i : Fin 8, n = 8 + i.val ∧ (ex.ev n).kind = accessKind true (bufLoc 2 i) 0) ∨
    ∃ i p b k, Ev R ex v n i p ∧ access i p = some (true, b, k) := by
  rcases event_cases h.events hW.1 with hn | hn | ⟨m, hm, rfl⟩
  · have hk := (hostPre h.events (R := R) hn).kind
    have hk' : (ex.ev n).kind = _ := hk
    have hget : some (ex.ev n).kind = ((dispatch x).hostWrites ++ [.deviceAvail, .deviceVis])[n]? := by
      rw [hk]; exact (List.getElem?_eq_getElem _).symm
    rw [hostWrites_eq] at hget
    rw [pre_len] at hn
    have hWk : (ex.ev n).isW = true := hW.2
    by_cases h1 : n < 8
    · refine .inl ⟨⟨n, h1⟩, rfl, ?_⟩
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa using h1)] at hget
      simpa [h1, accessKind, bufLoc] using hget
    · by_cases h2 : n < 16
      · refine .inr (.inl ⟨⟨n - 8, by omega⟩, by simp only; omega, ?_⟩)
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simpa using h1)] at hget
        simpa [show n - 8 < 8 by omega, accessKind, bufLoc] using hget
      · rw [List.getElem?_append_right (by simp; omega)] at hget
        simp only [List.length_append, List.length_map, List.length_finRange] at hget
        rcases (by omega : n = 16 ∨ n = 17) with rfl | rfl
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.sub_self] at hget
          simp [MemEvent.isW, hget] at hWk
        · simp only [show 17 - (8 + 8) = 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
          simp [MemEvent.isW, hget] at hWk
  · obtain ⟨i, p, E⟩ := ev_of_shader h hv hn
    cases ha : access i p with
    | none => exact absurd ((E.none ha).symm.trans (isAccess_of_isW hW.2)) (by decide)
    | some a =>
      obtain ⟨w, b, k⟩ := a
      obtain rfl : w = true := (accessKind_facts (E.kind ha)).2.2.2.1.symm.trans hW.2
      exact .inr (.inr ⟨i, p, b, k, E, ha⟩)
  · exfalso
    have hk := (hostPost h.events hm).kind
    have hmem := List.getElem_mem (l := [.deviceAvail, .deviceVis] ++
      (dispatch x).cells.map fun (l, w, _) => EventKind.read l w (R.out l) false) (n := m)
      (by simpa [post_length] using hm)
    rw [← hk] at hmem
    have hw : (ex.ev _).isW = true := hW.2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
    rcases hmem with (hq | hq) | ⟨⟨l, w, c⟩, -, hq⟩
    · simp [MemEvent.isW, hq] at hw
    · simp [MemEvent.isW, hq] at hw
    · simp [MemEvent.isW, ← hq] at hw

/-! ## Values -/

theorem footprint (hl : ex.layout = .distinct) {n m : Nat} {l : MemLoc} {w w' : Bool} {a a' : BitVec 32}
    (h1 : (ex.ev n).kind = accessKind w l a) (h2 : (ex.ev m).kind = accessKind w' l a')
    (hh : Home.of l.storageClass (ex.ev n).thread = Home.of l.storageClass (ex.ev m).thread) :
    (ex.ev n).sameFootprint ex.layout (ex.ev m) = true := by
  have f1 := accessKind_facts h1
  have f2 := accessKind_facts h2
  rw [hl]
  simp [MemEvent.sameFootprint, MemEvent.overlaps, MemEvent.base, Layout.distinct, f1.1, f1.2.1, f1.2.2.1, f2.1, f2.2.1, f2.2.2.1, hh, Nat.blt]

theorem home_tid (l : MemLoc) (hl : l.storageClass = .workgroup ∨ l.storageClass = .storageBuffer)
    (i j : Fin 8) : Home.of l.storageClass (tid i) = Home.of l.storageClass (tid j) := by
  rcases hl with h | h <;> simp [h, Home.of, StorageClass.isInvocationPrivate, tid]

theorem home_buffer (l : MemLoc) (hl : l.storageClass = .storageBuffer) (a b : ThreadId) :
    Home.of l.storageClass a = Home.of l.storageClass b := by
  simp [hl, Home.of, StorageClass.isInvocationPrivate]

theorem vals_of_kind {e : MemEvent} {w : Bool} {l : MemLoc} {a : BitVec 32} (h : e.kind = accessKind w l a) :
    (w = false → e.readVal = word a) ∧ (w = true → e.writtenVal = word a) := by
  cases w <;> simp [accessKind] at h <;> simp [MemEvent.readVal, MemEvent.writtenVal, h]

/-- The kernel's results, for the values `v` its loads return. -/
theorem values {pol : SimtStepPolicy} (he : VulkanDispatchExec pol (dispatch x) R ex) (hv : Traces R v) :
    (∀ i, v i 0 = (x i).toBitVec) ∧
    (∀ (i j : Fin 8) (p q : Fin 11) (k : Nat), access i p = some (false, 1, k) →
      access j q = some (true, 1, k) → q.val / 3 < p.val / 3 → value (v i) p = value (v j) q) ∧
    ∀ i : Fin 8, R.out (outAt i) = word (acc (v i) 3) := by
  have h := he.staged
  have hd := Ev.disjoint h hv
  have uniq := (epoch_disjoint_dispatch_raceFree_and_deterministic he
    (show allInstrs prog Instr.fullBarrier = true by decide) hd).2.2
  have host0 : ∀ {n}, n < 16 → (dispatch x).stage R n = 0 := fun hn =>
    Staged.stage_pre (by rw [pre_len]; omega)
  refine ⟨fun i => ?_, fun i j p q k ha hb hlt => ?_, fun i => ?_⟩
  · -- the input: written by the host only
    obtain ⟨n, E⟩ := ev_exists h hv i 0
    have hk := E.kind (w := false) (b := 0) (k := i) rfl
    have hw : ex.W i.val := by
      have hk0 := hostPre h.events (R := R) (i := i.val) (by rw [pre_len]; omega)
      refine ⟨hk0.lt, ?_⟩
      have hget : some (ex.ev i.val).kind = ((dispatch x).hostWrites ++ [.deviceAvail, .deviceVis])[i.val]? := by
        rw [hk0.kind]; exact (List.getElem?_eq_getElem _).symm
      rw [hostWrites_eq, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp)] at hget
      simp at hget
      simp [MemEvent.isW, hget]
    obtain ⟨j, hj, hkw⟩ | ⟨j, hj, -⟩ | ⟨j, p, b, k, F, -⟩ := write_cases h hv hw
    · obtain rfl : i = j := Fin.ext hj
      have hR : ex.R n := ⟨E.lt, (accessKind_facts hk).2.2.2.2⟩
      have hval := uniq i.val n hw hR (footprint h.layout hkw hk (home_buffer _ rfl _ _)) (by
          rw [host0 (by omega), E.stage]; omega) (fun w' hw' hs hst hne => ?_) (fun w' hw' hs hst => ?_)
      · rw [(vals_of_kind hk).1 rfl, (vals_of_kind hkw).2 rfl] at hval
        exact word_inj hval
      · exfalso
        have f := accessKind_facts hkw
        rcases write_cases h hv hw' with ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | ⟨j, p, b, k, F, -⟩
        · have g := accessKind_facts hj
          exact hne (same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩).2
        · have g := accessKind_facts hj
          have := (same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩).1
          exact absurd this (by decide)
        · rw [F.stage, host0 (by omega)] at hst; omega
      · exfalso
        have f := accessKind_facts hkw
        rcases write_cases h hv hw' with ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | ⟨j, p, b, k, F, hF⟩
        · rw [host0 (by omega), host0 (by omega)] at hst; omega
        · rw [host0 (by omega), host0 (by omega)] at hst; omega
        · have g := accessKind_facts (F.kind hF)
          obtain ⟨rfl, -⟩ := same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩
          have := inputs_kept j p
          rw [hF] at this
          simp at this
    · omega
    · have := F.stage
      rw [host0 (by omega)] at this; omega
  · -- a shared word: written once, in an earlier epoch
    obtain ⟨n, E⟩ := ev_exists h hv i p
    obtain ⟨m, F⟩ := ev_exists h hv j q
    have hk := E.kind ha
    have hkw := F.kind hb
    have f := accessKind_facts hkw
    have only : ∀ w', ex.W w' → ex.sloc w' m → w' = m := by
      intro w' hw' hs
      rcases write_cases h hv hw' with ⟨j', rfl, hj⟩ | ⟨j', rfl, hj⟩ | ⟨j', p', b', k', F', hF⟩
      · have g := accessKind_facts hj
        exact absurd (same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩).1 (by decide)
      · have g := accessKind_facts hj
        exact absurd (same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩).1 (by decide)
      · have g := accessKind_facts (F'.kind hF)
        obtain ⟨rfl, rfl⟩ := same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩
        have := writers j' j p' q
        rw [hF, hb] at this
        simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          beq_iff_eq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ev_unique h F' F
    have hval := uniq m n ⟨F.lt, f.2.2.2.1⟩ ⟨E.lt, (accessKind_facts hk).2.2.2.2⟩
      (footprint h.layout hkw hk (by rw [F.thread, E.thread]; exact home_tid _ (.inl rfl) _ _))
      (by rw [F.stage, E.stage]; omega)
      (fun w' hw' hs _ hne => absurd (only w' hw' hs) hne)
      (fun w' hw' hs hst => by rw [only w' hw' hs] at hst; exact absurd hst (Nat.lt_irrefl _))
    rw [(vals_of_kind hk).1 rfl, (vals_of_kind hkw).2 rfl] at hval
    exact word_inj hval
  · -- the output, read back by the host
    obtain ⟨m, F⟩ := ev_exists h hv i 10
    have hkw := F.kind (w := true) (b := 2) (k := i) rfl
    have f := accessKind_facts hkw
    have hcl : ((dispatch x).cells.map fun c => (c.1, c.2.1)).length = 16 := by rw [cells_eq]; rfl
    rw [List.length_map] at hcl
    have hlt : 10 + i.val < ((dispatch x).post R.out).length := by rw [post_length, hcl]; omega
    have hp := hostPost h.events (R := R) hlt
    let n := (dispatch x).pre.length + ((dispatch x).shader R).length + (10 + i.val)
    have hk : (ex.ev n).kind = .read (outAt i) 4 (R.out (outAt i)) false := by
      have hc : ((dispatch x).cells.map fun c => (c.1, c.2.1))[8 + i.val]? = some (outAt i, 4) := by
        rw [cells_eq, List.getElem?_append_right (by simp)]
        simp
      rw [List.getElem?_map, Option.map_eq_some_iff] at hc
      obtain ⟨⟨l, w, c⟩, hc, he⟩ := hc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hget : some (ex.ev n).kind = ([.deviceAvail, .deviceVis] ++ (dispatch x).cells.map
          fun (l, w, _) => EventKind.read l w (R.out l) false)[10 + i.val]? := by
        rw [hp.kind]; exact (List.getElem?_eq_getElem _).symm
      rw [List.getElem?_append_right (by simp; omega)] at hget
      simp only [List.length_cons, List.length_nil, show 10 + i.val - (0 + 1 + 1) = 8 + i.val by omega,
        List.getElem?_map, hc, Option.map_some, Option.some.injEq] at hget
      exact hget
    have hR : ex.R n := ⟨hp.lt, by simp [MemEvent.isR, hk]⟩
    have hfp : (ex.ev m).sameFootprint ex.layout (ex.ev n) = true := by
      have hh := home_buffer (outAt i) rfl (ex.ev m).thread (ex.ev n).thread
      have m1 : (ex.ev m).loc = outAt i := f.1
      have n1 : (ex.ev n).loc = outAt i := by simp [MemEvent.loc, hk]
      have n2 : (ex.ev n).width = 4 := by simp [MemEvent.width, hk]
      have n3 : (ex.ev n).isAccess = true := isAccess_of_isR hR.2
      rw [h.layout]
      simp [MemEvent.sameFootprint, MemEvent.overlaps, MemEvent.base, Layout.distinct, m1, f.2.1, f.2.2.1, n1, n2, n3, Nat.blt, hh]
    have only : ∀ w', ex.W w' → ex.sloc w' m → w' = m ∨ (dispatch x).stage R w' = 0 := by
      intro w' hw' hs
      rcases write_cases h hv hw' with ⟨j', rfl, hj⟩ | ⟨j', rfl, hj⟩ | ⟨j', p', b', k', F', hF⟩
      · exact .inr (host0 (by omega))
      · exact .inr (host0 (by omega))
      · have g := accessKind_facts (F'.kind hF)
        obtain ⟨rfl, rfl⟩ := same_word h.layout hs ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩
        have := writers j' i p' 10
        rw [hF, show access i 10 = some (true, 2, i.val) from rfl] at this
        simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          beq_iff_eq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact .inl (ev_unique h F' F)
    have hval := uniq m n ⟨F.lt, f.2.2.2.1⟩ hR hfp
      (by rw [show (dispatch x).stage R n = _ from Staged.stage_post _]; exact (h.stage_shader F.shader).2)
      (fun w' hw' hs hst hne => by
        rcases only w' hw' hs with hq | hq
        · exact absurd hq hne
        · rw [hq, F.stage] at hst; omega)
      (fun w' hw' hs hst => by
        rcases only w' hw' hs with rfl | hq
        · exact absurd hst (Nat.lt_irrefl _)
        · rw [hq] at hst; omega)
    rw [(vals_of_kind hkw).2 rfl, show (ex.ev n).readVal = R.out (outAt i) by simp [MemEvent.readVal, hk]] at hval
    exact hval

end

/-- The partner of `i` in round `r`. -/
def partner (i : Fin 8) (r : Fin 3) : Fin 8 :=
  ⟨i.val ^^^ 2 ^ r.val, (by decide : ∀ (i : Fin 8) (r : Fin 3), i.val ^^^ 2 ^ r.val < 8) i r⟩

/-- Three rounds of pairwise exchange add up all eight terms. -/
theorem exchange_sum (f : Fin 8 → BitVec 32) (i : Fin 8) :
    f i + f (partner i 0) + (f (partner i 1) + f (partner (partner i 1) 0)) +
      (f (partner i 2) + f (partner (partner i 2) 0) +
        (f (partner (partner i 2) 1) + f (partner (partner (partner i 2) 1) 0))) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  match i with
  | 0 =>
    show f 0 + f 1 + (f 2 + f 3) + (f 4 + f 5 + (f 6 + f 7)) = _
    ac_rfl
  | 1 =>
    show f 1 + f 0 + (f 3 + f 2) + (f 5 + f 4 + (f 7 + f 6)) = _
    ac_rfl
  | 2 =>
    show f 2 + f 3 + (f 0 + f 1) + (f 6 + f 7 + (f 4 + f 5)) = _
    ac_rfl
  | 3 =>
    show f 3 + f 2 + (f 1 + f 0) + (f 7 + f 6 + (f 5 + f 4)) = _
    ac_rfl
  | 4 =>
    show f 4 + f 5 + (f 6 + f 7) + (f 0 + f 1 + (f 2 + f 3)) = _
    ac_rfl
  | 5 =>
    show f 5 + f 4 + (f 7 + f 6) + (f 1 + f 0 + (f 3 + f 2)) = _
    ac_rfl
  | 6 =>
    show f 6 + f 7 + (f 4 + f 5) + (f 2 + f 3 + (f 0 + f 1)) = _
    ac_rfl
  | 7 =>
    show f 7 + f 6 + (f 5 + f 4) + (f 3 + f 2 + (f 1 + f 0)) = _
    ac_rfl

/-- **Every consistent execution computes the sum**, under every subgroup model: there is no data race, and
after the dispatch the host reads the exact sum (modulo `2^32`) in every element of `sum`. -/
theorem allReduce_correct {pol : SimtStepPolicy} {x : Fin 8 → UInt32} {R : (dispatch x).Runs}
    {ex : Memory.Exec} (h : VulkanDispatchExec pol (dispatch x) R ex) :
    VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧ ∀ i : Fin 8, R.out (outAt i) =
      (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7).toUInt64 := by
  obtain ⟨v, hv⟩ := traces h
  have hrf := epoch_disjoint_dispatch_raceFree_and_deterministic h
    (show allInstrs prog Instr.fullBarrier = true by decide) (Ev.disjoint h.staged hv)
  obtain ⟨h0, hs, ho⟩ := values h hv
  refine ⟨hrf.1, hrf.2.1, fun i => ?_⟩
  have h1 : ∀ i, v i 1 = acc (v (partner i 0)) 0 := fun i => hs i (partner i 0) 3 1 _ rfl rfl (by decide)
  have h2 : ∀ i, v i 2 = acc (v (partner i 1)) 1 := fun i => hs i (partner i 1) 6 4 _ rfl rfl (by decide)
  have h3 : ∀ i, v i 3 = acc (v (partner i 2)) 2 := fun i => hs i (partner i 2) 9 7 _ rfl rfl (by decide)
  rw [ho i]
  have hsum : acc (v i) 3 = (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7).toBitVec := by
    simp only [acc, h3, h2, h1, h0, UInt32.toBitVec_add]
    exact exchange_sum (fun i => (x i).toBitVec) i
  rw [hsum]
  apply UInt64.toNat_inj.1
  simp only [word, UInt32.toNat_toUInt64]
  rw [show ∀ b : BitVec 64, (UInt64.ofBitVec b).toNat = b.toNat from fun _ => rfl, BitVec.toNat_setWidth]
  have := (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7).toBitVec.isLt
  show _ % _ = (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7).toBitVec.toNat
  omega

#leanspv_verify_axioms allReduce_safe
#leanspv_verify_axioms allReduce_correct

end LeanSpv.Vulkan.AllReduce
