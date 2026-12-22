import LeanSpv.Verify.Segments
import LeanSpv.Verify.Blake3
import LeanSpv.Verify.Blake3CompressBinary

/-!
# The lanes of `Blake3Compress` (`LeanSpv.Verify.Blake3CompressLanes`)

A lane loads 28 words, runs seven rounds of 176 instructions, and stores 16 words. Round `r` writes registers `176 r`
above those of round 0, so its input state is found by adding `176 r` (`stateIds`).
-/

namespace LeanSpv.Verify.Blake3Compress

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift LeanSpv.Verify.Blake3

/-! ## The dispatch -/

/-- One subgroup of 32 lanes with 28 words of input each. -/
def dispatch (x : Fin 896 → UInt32) : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 1
  sgSize := 32
  regs w g t := entry.regs 32 w g t
  mem := [
    .ofWords .storageBuffer 0 .u32 (List.ofFn fun i => some ((x i).toBitVec.setWidth 64)),
    .ofWords .storageBuffer 1 .u32 (List.replicate 512 (some 0))]

/-- Memory of the right extent. -/
def mem₀ : Mem := [⟨.storageBuffer, 0, List.replicate 3584 none⟩, ⟨.storageBuffer, 1, List.replicate 2048 none⟩]

theorem extent (x : Fin 896 → UInt32) : SameShape (dispatch x).mem mem₀ := by
  simp only [SameShape, mem₀, dispatch, bufShape, Buffer.ofWords, flatMap_elemBytes_length, List.map_cons,
    List.map_nil, List.length_ofFn, List.length_replicate, ElemTy.bytes]

/-! ## Segments -/

def inAt (n : Nat) : MemLoc := ⟨.storageBuffer, 0, 4 * n⟩
def outAt (n : Nat) : MemLoc := ⟨.storageBuffer, 1, 4 * n⟩

/-- The program has no collectives. -/
def dec : Results := fun _ _ => .scalar .poison

def lane₀ (t : Nat) : Thread := { dyn := .entry 10477, regs := entry.regs 32 0 0 t }

/-- The lane's copy of its index. -/
def priv (t : Nat) : Mem := [.ofWords .private_ 0 .u32 [some (BitVec.ofNat 64 t)]]

def u32 (r : Id) (v : BitVec 32) : Id × Value := (r, .scalar (.u32 v))

/-- Registers of the chaining value and of the message. -/
def cvIds : List Id := [10484, 10487, 10490, 10493, 10496, 10499, 10502, 10505]
def blockIds : List Id :=
  [10508, 10511, 10514, 10517, 10520, 10523, 10526, 10529, 10532, 10535, 10538, 10541, 10544, 10547, 10550, 10553]

/-- Registers of the state before round `r`. -/
def stateIds : Nat → List Id
  | 0 => cvIds ++ [3819, 3821, 3823, 3825, 10556, 10559, 10562, 10565]
  | r + 1 => [10666, 10688, 10710, 10732, 10741, 10675, 10697, 10719, 10715, 10737, 10671, 10693, 10692, 10714, 10736,
      10670].map (· + .ofNat (176 * r))

def bind (ids : List Id) (ws : Words) : List (Id × Value) := List.zipWith u32 ids ws

/-- Lane `t` before round `r`, with state `s` and message `m`. -/
def before (r t : Nat) (cv s m : Words) : Thread :=
  { dyn := .step (.entry 10477) 10479, pc := 87 + 176 * r, prev := 10477, priv := priv t, po := 28
    regs := bind (stateIds r) s ++ bind blockIds m ++ bind cvIds cv ++ u32 10482 (BitVec.ofNat 32 (16 * t)) :: entry.consts }

/-- The end. -/
def done (t : Nat) : Thread :=
  { running := false, dyn := .step (.entry 10477) 10479, pc := 1382, prev := 10477, regs := [], priv := priv t, po := 44 }

/-- An evaluation of a segment without collectives and barriers. -/
def Seg (k : Nat) (o : Nat → Oracle) (th c : Thread) (es : List LaneEvent) : Prop :=
  (laneTrail prog mem₀ dec o k th).map (outcome c) = some (withRegs c [], c.regs.map (some ·.2), es, [])

theorem Seg.reaches {k : Nat} {o : Nat → Oracle} {th c : Thread} {es : List LaneEvent} (h : Seg k o th c es) :
    Reaches prog mem₀ dec o k th es [] c := .of_eval h

/-- What the lane loads into word `n` of its input: step `9 + 3 n`. -/
def input (o : Nat → Oracle) (n : Nat) : BitVec 32 := loaded (o (9 + 3 * n))

def cvOf (o : Nat → Oracle) : Words := (List.range 8).map (input o)
def blockOf (o : Nat → Oracle) : Words := (List.range 16).map fun k => input o (8 + k)
def initialOf (o : Nat → Oracle) : Words := initial (cvOf o) (input o 24) (input o 25) (input o 26) (input o 27)

/-- The loads and the stores of lane `t`. -/
def loads (t : Nat) (o : Nat → Oracle) : List LaneEvent :=
  (List.range 28).map fun n => readBuf (inAt (28 * t + n)) (loadedWord (o (9 + 3 * n)))
/-- The two halves are written alternately. -/
def stores (t : Nat) (ws : Words) : List LaneEvent :=
  (List.range 8).flatMap fun k => [writeBuf (outAt (16 * t + k)) (Verify.word (Blake3.word ws k)),
    writeBuf (outAt (16 * t + (8 + k))) (Verify.word (Blake3.word ws (8 + k)))]

/-- Compare two segments for a table of lanes or rounds. -/
theorem seg_table {a n k : Nat} {o : Nat → Oracle} {th c : Nat → Thread} {es : Nat → List LaneEvent}
    (h : ((List.range' a n).map fun i => (laneTrail prog mem₀ dec o k (th i)).map (outcome (c i))) =
      (List.range' a n).map fun i => some (withRegs (c i) [], (c i).regs.map (some ·.2), es i, []))
    {i : Nat} (h1 : a ≤ i) (h2 : i < a + n) : Seg k o (th i) (c i) (es i) :=
  List.map_inj_left.mp h i (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem list8 {l : Words} (h : l.length = 8) : ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

theorem list16 {l : Words} (h : l.length = 16) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
    l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩

set_option maxHeartbeats 4000000

/-- **To the first round**: 91 steps with 28 loads. -/
theorem seg_loads (o : Nat → Oracle) {t : Nat} (ht : t < 32) :
    Seg 91 o (lane₀ t) (before 0 t (cvOf o) (initialOf o) (blockOf o)) (loads t o) :=
  seg_table (a := 0) (n := 32) (th := lane₀) (c := fun t => before 0 t (cvOf o) (initialOf o) (blockOf o))
    (es := fun t => loads t o) (by kernel_rfl) (Nat.zero_le _) (by omega)

/-- **Round 0**, on a state that is still made of the inputs. -/
theorem seg_round0 (o : Nat → Oracle) (t : Nat) {cv m : Words} (a b c d : BitVec 32) (hc : cv.length = 8) (hm : m.length = 16) :
    Seg 176 o (before 0 t cv (initial cv a b c d) m) (before 1 t cv (round (initial cv a b c d) m) m) [] := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := list8 hc
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, rfl⟩ := list16 hm
  unfold Seg; kernel_rfl

/-- **Round `r`**, on any state: 176 steps. -/
theorem seg_round (o : Nat → Oracle) (t : Nat) {cv s m : Words} (hc : cv.length = 8) (hs : s.length = 16) (hm : m.length = 16)
    {r : Nat} (h1 : 1 ≤ r) (h2 : r < 7) :
    Seg 176 o (before r t cv s m) (before (r + 1) t cv (round s (schedule m r)) m) [] := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := list8 hc
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, rfl⟩ := list16 hs
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, rfl⟩ := list16 hm
  exact seg_table (a := 1) (n := 6) (th := fun r => before r t _ _ _) (c := fun r => before (r + 1) t _ (round _ (schedule _ r)) _)
    (es := fun _ => []) (by kernel_rfl) h1 (by omega)

/-- **From the last round to the end**: 64 steps with the feed-forward and 16 stores. -/
theorem seg_stores (o : Nat → Oracle) {cv s m : Words} (hc : cv.length = 8) (hs : s.length = 16) (hm : m.length = 16)
    {t : Nat} (ht : t < 32) : Seg 64 o (before 7 t cv s m) (done t) (stores t (feedForward cv s)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := list8 hc
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, rfl⟩ := list16 hs
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, rfl⟩ := list16 hm
  exact seg_table (a := 0) (n := 32) (th := fun t => before 7 t _ _ _) (c := done) (es := fun t => stores t (feedForward _ _))
    (by kernel_rfl) (Nat.zero_le _) (by omega)

/-! ## The run -/

theorem more_rounds {o : Nat → Oracle} {t : Nat} {th : Thread} {cv s m : Words} (hc : cv.length = 8) (hs : s.length = 16)
    (hm : m.length = 16) (h0 : Reaches prog mem₀ dec o 176 th [] [] (before 1 t cv (rounds s m 1) m)) : ∀ n, n ≤ 6 →
    Reaches prog mem₀ dec o (176 + 176 * n) th [] [] (before (n + 1) t cv (rounds s m (n + 1)) m) := by
  intro n
  induction n with
  | zero => exact fun _ => h0
  | succ n ih =>
    intro h
    rw [show 176 + 176 * (n + 1) = 176 + 176 * n + 176 by omega]
    exact (ih (by omega)).trans (seg_round (fun i => o (176 + 176 * n + i)) t hc ((rounds_length s m (n + 1)).trans hs) hm
      (r := n + 1) (by omega) (by omega)).reaches

/-- What a lane computes from its loads. -/
def output (o : Nat → Oracle) : Words := compress (cvOf o) (blockOf o) (input o 24) (input o 25) (input o 26) (input o 27)

/-- The events of lane `t`. -/
def evs (t : Nat) (o : Nat → Oracle) : List LaneEvent := loads t o ++ stores t (output o)

/-- **The symbolic run of every lane**, whatever its loads return: 1387 steps that meet no other lane. -/
theorem lane_run {t : Nat} (ht : t < 32) (o : Nat → Oracle) :
    laneRows prog mem₀ dec o 1387 (lane₀ t) = some (false, evs t o, []) :=
  have hc : (cvOf o).length = 8 := rfl
  have hm : (blockOf o).length = 16 := rfl
  have hs : (initialOf o).length = 16 := rfl
  (((seg_loads o ht).reaches.trans
    (more_rounds hc hs hm (seg_round0 _ t _ _ _ _ hc hm).reaches 6 (Nat.le_refl _))).trans
    (seg_stores _ hc ((rounds_length _ _ 7).trans hs) hm ht).reaches).rows rfl

#leanspv_verify_axioms lane_run

end LeanSpv.Verify.Blake3Compress
