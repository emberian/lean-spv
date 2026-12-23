import LeanSpv.Verify.Lanes
import LeanSpv.Verify.FissionScanBinary

/-!
# The lanes of `FissionScan` (`LeanSpv.Verify.FissionScanLanes`)

The dispatch, and the events of each invocation as a function of what it loads and of the results of its two subgroup
operations.
-/

namespace LeanSpv.Verify.FissionScan

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift

/-! ## The dispatch -/

/-- One workgroup of four subgroups of 32: the accumulator at the start, its cap, and 128 fees. -/
def dispatch (start cap : UInt32) (fee : Fin 128 → UInt32) : Dispatch where
  prog := prog
  numWg := 1
  sgPerWg := 4
  sgSize := 32
  regs w g t := entry.regs 32 w g t
  mem := [
    .ofWords .storageBuffer 0 .u32 (some (start.toBitVec.setWidth 64) :: some (cap.toBitVec.setWidth 64) ::
      List.ofFn fun i => some ((fee i).toBitVec.setWidth 64)),
    .ofWords .workgroup 42 .u32 (List.replicate 4 none),
    .ofWords .storageBuffer 1 .u32 (List.replicate 128 (some 0))]

/-- Memory of the right extent. -/
def mem₀ : Mem := [⟨.storageBuffer, 0, List.replicate 520 none, false⟩, ⟨.workgroup, 42, List.replicate 16 none, false⟩,
  ⟨.storageBuffer, 1, List.replicate 512 none, false⟩]

theorem extent (s c : UInt32) (x : Fin 128 → UInt32) : SameShape (dispatch s c x).mem mem₀ := by
  simp only [SameShape, mem₀, dispatch, bufShape, frozen, Buffer.ofWords, flatMap_elemBytes_length, List.map_cons,
    List.map_nil, List.length_cons, List.length_ofFn, List.length_replicate, ElemTy.bytes]

/-! ## One lane -/

/-- Word `n` of the input: the accumulator, the cap, and then the fees. -/
def inAt (n : Nat) : MemLoc := ⟨.storageBuffer, 0, 4 * n⟩
def spineAt (g : Nat) : MemLoc := ⟨.workgroup, 42, 4 * g⟩
def outAt (i : Nat) : MemLoc := ⟨.storageBuffer, 1, 4 * i⟩

/-- The results of both subgroup operations are 32-bit words. -/
def dec : Results := fun _ rv => .scalar (.u32 (BitVec.ofNat 32 rv))

/-- Lane `i % 32` of subgroup `i / 32` at the start. -/
def lane₀ (i : Fin 128) : Thread := { dyn := .entry 87, regs := entry.regs 32 0 (i.val / 32) (i.val % 32) }

/-- The last lane of a subgroup leaves the subgroup's total, … -/
def last (i : Fin 128) : Bool := i.val % 32 == 31
/-- … and lane `t` picks up the total of subgroup `t` if that comes before its own. -/
def picks (i : Fin 128) : Bool := Nat.blt (i.val % 32) (i.val / 32)

/-- The steps at which a lane is at the barrier and at the second subgroup operation. -/
def barrierStep (i : Fin 128) : Nat := if last i then 23 else 18
def carryStep (i : Fin 128) : Nat := barrierStep i + if picks i then 8 else 6
def steps (i : Fin 128) : Nat := carryStep i + 11

/-- What a lane leaves for the later subgroups. -/
def total (o : Nat → Oracle) : BitVec 32 := BitVec.ofNat 32 (o 14) + loaded (o 13)

/-- What a lane brings to the second subgroup operation. -/
def share (i : Fin 128) (o : Nat → Oracle) : BitVec 32 := if picks i then loaded (o (barrierStep i + 5)) else 0

/-- `min`, as the shader computes it. -/
def umin (a b : BitVec 32) : BitVec 32 := if a.ule b then a else b

/-- The events of invocation `i`. Step 13 loads the fee and step 14 is the scan; the total of an earlier subgroup is
loaded 5 steps after the barrier, and the accumulator and its cap 2 and 6 steps after the second operation. -/
def evs (i : Fin 128) (o : Nat → Oracle) : List LaneEvent :=
  readBuf (inAt (2 + i)) (loadedWord (o 13)) ::
    ((if last i then [writeLds (spineAt (i.val / 32)) (word (total o))] else []) ++ barrier ::
    ((if picks i then [readLds (spineAt (i.val % 32)) (loadedWord (o (barrierStep i + 5)))] else []) ++
      [readBuf (inAt 0) (loadedWord (o (carryStep i + 2))), readBuf (inAt 1) (loadedWord (o (carryStep i + 6))),
        writeBuf (outAt i) (word (umin (loaded (o (carryStep i + 2)) + BitVec.ofNat 32 (o (carryStep i)) +
          BitVec.ofNat 32 (o 14)) (loaded (o (carryStep i + 6)))))]))

/-- The scan, the barrier and the sum of the totals: program points that every lane passes. -/
def scanPt : Dyn × Nat := (.step (.entry 87) 91, 6)
def barrierPt : Dyn × Nat := (.merge (.step (.entry 87) 91) 102, 1)
def carryPt : Dyn × Nat := (.merge (.merge (.step (.entry 87) 91) 102) 108, 1)

def rows (i : Fin 128) : List ((Dyn × Nat) × Nat) := [(scanPt, 14), (barrierPt, barrierStep i), (carryPt, carryStep i)]

set_option maxHeartbeats 2000000 in
/-- **The symbolic run of every invocation**, whatever its loads and the subgroup operations return. -/
theorem lane_run (i : Fin 128) (o : Nat → Oracle) :
    laneRows prog mem₀ dec o (steps i) (lane₀ i) = some (false, evs i o, rows i) :=
  of_table (f := fun i => laneRows prog mem₀ dec o (steps i) (lane₀ i)) (g := fun i => some (false, evs i o, rows i))
    (by kernel_rfl) i

/-- What each lane brings to the scan, … -/
theorem scan_operand (i : Fin 128) (o : Nat → Oracle) :
    (laneN prog mem₀ dec o 14 (lane₀ i)).map (fun r => operands [96] r.1) = some [.scalar (.u32 (loaded (o 13)))] :=
  of_table (f := fun i => (laneN prog mem₀ dec o 14 (lane₀ i)).map fun r => operands [96] r.1)
    (g := fun _ => some [.scalar (.u32 (loaded (o 13)))]) (by kernel_rfl) i

/-- … and to the sum. -/
theorem carry_operand (i : Fin 128) (o : Nat → Oracle) :
    (laneN prog mem₀ dec o (carryStep i) (lane₀ i)).map (fun r => operands [109] r.1) =
      some [.scalar (.u32 (share i o))] :=
  of_table (f := fun i => (laneN prog mem₀ dec o (carryStep i) (lane₀ i)).map fun r => operands [109] r.1)
    (g := fun i => some [.scalar (.u32 (share i o))]) (by kernel_rfl) i

end LeanSpv.Verify.FissionScan
