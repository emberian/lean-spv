import LeanSpv.Verify.Lanes
import LeanSpv.Verify.LtHashReduceBinary

/-!
# The lanes of `LtHashReduce` (`LeanSpv.Verify.LtHashReduceLanes`)

The dispatch, and the events of each lane as a function of what it loads. `LtHashReduceRun0`, `LtHashReduceRun1` and
`LtHashReduceRun2` evaluate the lanes; they are separate files so that they build in parallel.
-/

namespace LeanSpv.Verify.LtHashReduce

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-! ## The dispatch -/

/-- One workgroup of four subgroups of 32. Word `n` of partial hash `g` is `x (128 * g + n)`. -/
def dispatch (x : Fin 512 → UInt32) : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 4
  sgSize := 32
  regs w g t := entry.regs 32 w g t
  mem := [
    .ofWords .storageBuffer 0 .u32 (List.ofFn fun i => some ((x i).toBitVec.setWidth 64)),
    .ofWords .workgroup 63 .u32 (List.replicate 384 none),
    .ofWords .storageBuffer 1 .u32 (List.replicate 128 (some 0))]

/-- Memory of the right extent. -/
def mem₀ : Mem := [
  .ofWords .storageBuffer 0 .u32 (List.replicate 512 none),
  .ofWords .workgroup 63 .u32 (List.replicate 384 none),
  .ofWords .storageBuffer 1 .u32 (List.replicate 128 none)]

theorem extent (x : Fin 512 → UInt32) : SameShape (dispatch x).mem mem₀ := by
  simp only [SameShape, mem₀, dispatch, bufShape, Buffer.ofWords, flatMap_elemBytes_length, List.map_cons,
    List.map_nil, List.length_ofFn, List.length_replicate]

/-! ## One lane -/

def inAt (n : Nat) : MemLoc := ⟨.storageBuffer, 0, 4 * n⟩
def ldsAt (n : Nat) : MemLoc := ⟨.workgroup, 63, 4 * n⟩
def outAt (n : Nat) : MemLoc := ⟨.storageBuffer, 1, 4 * n⟩

/-- The program has no collectives. -/
def dec : Results := fun _ _ => .scalar .poison

def lane₀ (g t : Nat) : Thread := { dyn := .entry prog.entry, regs := entry.regs 32 0 g t }

/-- The shader's addition of two words as pairs of 16-bit integers. -/
def swar (a x : BitVec 32) : BitVec 32 := ((a &&& 4294901760#32) + (x &&& 4294901760#32)) ||| ((a + x) &&& 65535#32)

/-- Round `w` of lane `t` of a subgroup `g > 0`: copy a word. Its load is step `23 + 15 * w`. -/
def copyRound (g t w : Nat) (o : Nat → Oracle) : List LaneEvent := [
  readBuf (inAt (128 * g + (4 * t + w))) (loadedWord (o (23 + 15 * w))),
  writeLds (ldsAt (128 * (g - 1) + (4 * t + w))) (word (loaded (o (23 + 15 * w))))]

/-- Round `w` of lane `t` of subgroup 0: add up four words. The loads are steps `23 + 60 * w` and
`30 + 14 * k + 60 * w`. -/
def addRound (t w : Nat) (o : Nat → Oracle) : List LaneEvent := [
  readBuf (inAt (4 * t + w)) (loadedWord (o (23 + 60 * w))),
  readLds (ldsAt (4 * t + w)) (loadedWord (o (30 + 60 * w))),
  readLds (ldsAt (128 + (4 * t + w))) (loadedWord (o (44 + 60 * w))),
  readLds (ldsAt (256 + (4 * t + w))) (loadedWord (o (58 + 60 * w))),
  writeBuf (outAt (4 * t + w)) (word (swar (swar (swar (loaded (o (23 + 60 * w))) (loaded (o (30 + 60 * w))))
    (loaded (o (44 + 60 * w)))) (loaded (o (58 + 60 * w)))))]

/-- The events of a lane. -/
def evs (g t : Nat) (o : Nat → Oracle) : List LaneEvent :=
  if g = 0 then barrier :: (List.range 4).flatMap fun w => addRound t w o
  else ((List.range 4).flatMap fun w => copyRound g t w o) ++ [barrier]

def steps (g : Nat) : Nat := if g = 0 then 264 else 84

/-- The barrier, and the step at which a lane of subgroup `g` is there. -/
def rows (g : Nat) : List ((Dyn × Nat) × Nat) := [((.merge (.step (.entry prog.entry) 167) 188, 1), if g = 0 then 12 else 79)]

/-- What `lane_run` says of lane `t` of subgroup `g`. -/
def Runs (g t : Nat) : Prop := ∀ o, laneRows prog mem₀ dec o (steps g) (lane₀ g t) =
  some (false, evs g t o, rows g)

/-- `Runs` for the lanes `a`, …, `a + n - 1` of subgroup `g`, as an equation of lists that the kernel evaluates. -/
theorem runs_of_table {g a n t : Nat} (h : ∀ o, ((List.range' a n).map fun t => laneRows prog mem₀ dec o (steps g) (lane₀ g t)) =
    (List.range' a n).map fun t => some (false, evs g t o, rows g)) (h1 : a ≤ t) (h2 : t < a + n) : Runs g t := fun o =>
  List.map_inj_left.mp (h o) t (List.mem_range'_1.mpr ⟨h1, h2⟩)

end LeanSpv.Verify.LtHashReduce
