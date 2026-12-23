import LeanSpv.Verify.Segments
import LeanSpv.Verify.Gf2_64
import LeanSpv.Verify.Gf2_64ClmulBinary

/-!
# The lanes of `Gf2_64Clmul` (`LeanSpv.Verify.Gf2_64ClmulLanes`)

A lane loads three words, multiplies two of them in 16 rounds of a loop, and stores two words. The rounds are evaluated
for any values and any dynamic block of the loop header; only the first and the last segment depend on the lane.
-/

namespace LeanSpv.Verify.Gf2_64Clmul

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift LeanSpv.Verify.Gf2_64

/-! ## The dispatch -/

/-- One subgroup of 32 lanes: 32 twiddles and 32 pairs. -/
def dispatch (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 1
  sgSize := 32
  regs w g t := entry.regs 32 w g t
  mem := [
    .ofWords .storageBuffer 0 .u64 (List.ofFn fun i => some (tw i)),
    .ofWords .storageBuffer 1 .u64 (List.ofFn fun i => some (x i))]
  hostTy _ := .u64

/-- Memory of the right extent. -/
def mem₀ : Mem := [⟨.storageBuffer, 0, List.replicate 256 none, false⟩, ⟨.storageBuffer, 1, List.replicate 512 none, false⟩]

theorem extent (tw : Fin 32 → BitVec 64) (x : Fin 64 → BitVec 64) : SameShape (dispatch tw x).mem mem₀ := by
  simp only [SameShape, mem₀, dispatch, bufShape, frozen, Buffer.ofWords, flatMap_elemBytes_length, List.map_cons,
    List.map_nil, List.length_ofFn, List.length_replicate, ElemTy.bytes]

/-! ## Segments -/

def twAt (n : Nat) : MemLoc := ⟨.storageBuffer, 0, 8 * n⟩
def dataAt (n : Nat) : MemLoc := ⟨.storageBuffer, 1, 8 * n⟩

/-- The program has no collectives. -/
def dec : Results := fun _ _ => .scalar .poison

def lane₀ (t : Nat) : Thread := { dyn := .entry 406, regs := entry.regs 32 0 0 t }

/-- The lane's copy of its index. -/
def priv (t : Nat) : Mem := [.ofWords .private_ 0 .u32 [some (BitVec.ofNat 64 t)]]

def u64 (r : Id) (v : BitVec 64) : Id × Value := (r, .scalar (.u64 v))

/-- What stays the same in the loop: twiddle `w` and its multiples, `e`, `o`, and pointers to the pair of lane `t`. -/
def kept (t : Nat) (w e o : BitVec 64) : List (Id × Value) :=
  u64 411 w :: u64 414 e :: u64 417 o :: u64 418 (w <<< 1) :: u64 419 (w >>> 63) :: u64 420 (w <<< 2) :: u64 421 (w >>> 62) ::
    u64 422 (w <<< 3) :: u64 423 (w >>> 61) :: (413, .scalar (.ptr ⟨.storageBuffer, 1, 8 * (2 * t), .u64⟩)) ::
    (416, .scalar (.ptr ⟨.storageBuffer, 1, 8 * (2 * t + 1), .u64⟩)) :: entry.consts

/-- The first arrival at the loop header, … -/
def first (t : Nat) (w e o : BitVec 64) : Thread :=
  { dyn := .step (.step (.entry 406) 408) 424, prev := 408, regs := kept t w e o, priv := priv t, po := 3 }

/-- … and a later one, from block `p`, for the digit at `s` with the words `hi` and `lo` so far. -/
def head (p : Dyn) (t : Nat) (w e o hi lo : BitVec 64) (s : Nat) : Thread :=
  { dyn := .step p 424, prev := 475, stack := [⟨.step (.step (.entry 406) 408) 424, 477, none, []⟩]
    regs := u64 473 hi :: u64 474 lo :: (476, .scalar (.u32 (BitVec.ofNat 32 s))) :: kept t w e o, priv := priv t, po := 3 }

/-- The end. -/
def done (t : Nat) : Thread :=
  { running := false, dyn := .merge (.step (.step (.entry 406) 408) 424) 477, pc := 24, prev := 424, regs := [], priv := priv t, po := 5 }

/-- What a lane loads and stores. -/
def loads (t : Nat) (w e o : BitVec 64) : List LaneEvent := [readBuf64 (twAt t) w, readBuf64 (dataAt (2 * t)) e, readBuf64 (dataAt (2 * t + 1)) o]
def stores (t : Nat) (e o hi lo : BitVec 64) : List LaneEvent :=
  [writeBuf64 (dataAt (2 * t)) (e ^^^ reduce lo hi), writeBuf64 (dataAt (2 * t + 1)) (e ^^^ reduce lo hi ^^^ o)]

/-- An evaluation of a segment without collectives and barriers. -/
def Seg (k : Nat) (o : Nat → Oracle) (th c : Thread) (es : List LaneEvent) : Prop :=
  (laneTrail prog mem₀ dec o k th).map (outcome c) = some (withRegs c [], c.regs.map (some ·.2), es, [])

theorem Seg.reaches {k : Nat} {o : Nat → Oracle} {th c : Thread} {es : List LaneEvent} (h : Seg k o th c es) :
    Reaches prog mem₀ dec o k th es [] c := .of_eval h

/-- Compare two segments for a table of lanes or digits. -/
theorem seg_table {a n k : Nat} {o : Nat → Oracle} {th c : Nat → Thread} {es : Nat → List LaneEvent}
    (h : ((List.range' a n).map fun i => (laneTrail prog mem₀ dec o k (th i)).map (outcome (c i))) =
      (List.range' a n).map fun i => some (withRegs (c i) [], (c i).regs.map (some ·.2), es i, []))
    {i : Nat} (h1 : a ≤ i) (h2 : i < a + n) : Seg k o (th i) (c i) (es i) :=
  List.map_inj_left.mp h i (List.mem_range'_1.mpr ⟨h1, h2⟩)

set_option maxHeartbeats 1000000

/-- **To the loop**: 21 steps with the three loads. -/
theorem seg_first (o : Nat → Oracle) {t : Nat} (ht : t < 32) : Seg 21 o (lane₀ t)
    (first t (loaded64 (o 7)) (loaded64 (o 10)) (loaded64 (o 13))) (loads t (loaded64 (o 7)) (loaded64 (o 10)) (loaded64 (o 13))) :=
  seg_table (a := 0) (n := 32) (th := lane₀)
    (c := fun t => first t (loaded64 (o 7)) (loaded64 (o 10)) (loaded64 (o 13)))
    (es := fun t => loads t (loaded64 (o 7)) (loaded64 (o 10)) (loaded64 (o 13))) (by kernel_rfl) (Nat.zero_le _) (by omega)

/-- **Round 0**, in which nothing is shifted: 45 steps. -/
theorem seg_round0 (ot : Nat → Oracle) (t : Nat) (w e o : BitVec 64) : Seg 45 ot (first t w e o)
    (head (.cont (.step (.step (.entry 406) 408) 424) 475) t w e o (high w o 1) (low w o 1) 4) [] := by
  unfold Seg; kernel_rfl

/-- **Round `k`**: 50 steps, whatever the values. -/
theorem seg_round (ot : Nat → Oracle) (p : Dyn) (t : Nat) (w e o hi lo : BitVec 64) {k : Nat} (h1 : 1 ≤ k) (h2 : k < 16) :
    Seg 50 ot (head p t w e o hi lo (4 * k))
      (head (.cont (.step p 424) 475) t w e o (nextHigh w o hi (4 * k)) (nextLow w o lo (4 * k)) (4 * k + 4)) [] :=
  seg_table (a := 1) (n := 15) (th := fun k => head p t w e o hi lo (4 * k))
    (c := fun k => head (.cont (.step p 424) 475) t w e o (nextHigh w o hi (4 * k)) (nextLow w o lo (4 * k)) (4 * k + 4))
    (es := fun _ => []) (by kernel_rfl) h1 (by omega)

/-- **From the loop to the end**: 28 steps with the reduction and the two stores. -/
theorem seg_last (ot : Nat → Oracle) (p : Dyn) (w e o hi lo : BitVec 64) {t : Nat} (ht : t < 32) :
    Seg 28 ot (head p t w e o hi lo 64) (done t) (stores t e o hi lo) :=
  seg_table (a := 0) (n := 32) (th := fun t => head p t w e o hi lo 64) (c := done) (es := fun t => stores t e o hi lo)
    (by kernel_rfl) (Nat.zero_le _) (by omega)

/-! ## The run -/

/-- The block before the loop header in round `n + 1`. -/
def entryTo : Nat → Dyn
  | 0 => .cont (.step (.step (.entry 406) 408) 424) 475
  | n + 1 => .cont (.step (entryTo n) 424) 475

theorem rounds (ot : Nat → Oracle) (t : Nat) (w e o : BitVec 64) : ∀ n, n ≤ 15 →
    Reaches prog mem₀ dec ot (45 + 50 * n) (first t w e o) [] []
      (head (entryTo n) t w e o (high w o (n + 1)) (low w o (n + 1)) (4 * (n + 1)))
  | 0, _ => (seg_round0 ot t w e o).reaches
  | n + 1, h => (rounds ot t w e o n (by omega)).trans
      (seg_round (fun i => ot (45 + 50 * n + i)) (entryTo n) t w e o _ _ (k := n + 1) (by omega) (by omega)).reaches

/-- The events of lane `t`. Steps 7, 10 and 13 load the twiddle, `e` and `o`. -/
def evs (t : Nat) (o : Nat → Oracle) : List LaneEvent :=
  loads t (loaded64 (o 7)) (loaded64 (o 10)) (loaded64 (o 13)) ++
    stores t (loaded64 (o 10)) (loaded64 (o 13)) (high (loaded64 (o 7)) (loaded64 (o 13)) 16) (low (loaded64 (o 7)) (loaded64 (o 13)) 16)

/-- **The symbolic run of every lane**, whatever its loads return: 844 steps that meet no other lane. -/
theorem lane_run {t : Nat} (ht : t < 32) (o : Nat → Oracle) :
    laneRows prog mem₀ dec o 844 (lane₀ t) = some (false, evs t o, []) :=
  (((seg_first o ht).reaches.trans (rounds _ t _ _ _ 15 (Nat.le_refl _))).trans (seg_last _ _ _ _ _ _ _ ht).reaches).rows rfl

#leanspv_verify_axioms lane_run

end LeanSpv.Verify.Gf2_64Clmul
