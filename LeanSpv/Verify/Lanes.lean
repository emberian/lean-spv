import LeanSpv.Verify.KernelSound

/-!
# Tools for verifying kernels of 32-bit words (`LeanSpv.Verify.Lanes`)

Values that loads return as functions of the oracle, finite tables over lanes, the words of a host buffer, and
the value of an `OpGroupNonUniformIAdd` reduction.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-! ## Words -/

/-- A 32-bit word as the value of an event. -/
def word (v : BitVec 32) : UInt64 := ⟨v.setWidth 64⟩

/-- What a 32-bit load reports for the oracle value `rv`, … -/
def loadedWord (rv : Oracle) : UInt64 := ⟨ElemTy.u32.trunc (BitVec.ofNat 64 rv)⟩
/-- … and the value it leaves in the register. -/
def loaded (rv : Oracle) : BitVec 32 := (ElemTy.u32.trunc (BitVec.ofNat 64 rv)).setWidth 32

theorem word_inj {a b : BitVec 32} (h : word a = word b) : a = b := by
  simp only [word, UInt64.ofBitVec.injEq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  apply BitVec.eq_of_toNat_eq
  omega

theorem loadedWord_eq (rv : Oracle) : loadedWord rv = word (loaded rv) := by
  simp only [loadedWord, word, loaded, ElemTy.trunc, UInt64.ofBitVec.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, ElemTy.bits]
  omega

theorem word_toUInt64 (a : UInt32) : word a.toBitVec = a.toUInt64 := by
  apply UInt64.toNat_inj.1
  have := a.toBitVec.isLt
  simp only [word, UInt32.toNat_toUInt64]
  show (a.toBitVec.setWidth 64).toNat = a.toBitVec.toNat
  rw [BitVec.toNat_setWidth]
  omega

/-- The value loaded by an access that read the word `v`. -/
theorem loaded_of {rv : Oracle} {v : BitVec 32} (h : loadedWord rv = word v) : loaded rv = v :=
  word_inj ((loadedWord_eq rv).symm.trans h)

/-- The value of a 64-bit load, in the register and in the event. -/
def loaded64 (rv : Oracle) : BitVec 64 := ElemTy.u64.trunc (BitVec.ofNat 64 rv)

/-- An access to a 64-bit word of a descriptor. -/
def readBuf64 (l : MemLoc) (v : BitVec 64) : LaneEvent := ⟨.read l 8 ⟨v⟩ false, .queueFamily, .none, false⟩
def writeBuf64 (l : MemLoc) (v : BitVec 64) : LaneEvent := ⟨.write l 8 ⟨v⟩ false, .queueFamily, .none, false⟩

/-- An access to a descriptor, and to a shared variable. -/
def readBuf (l : MemLoc) (v : UInt64) : LaneEvent := ⟨.read l 4 v false, .queueFamily, .none, false⟩
def writeBuf (l : MemLoc) (v : UInt64) : LaneEvent := ⟨.write l 4 v false, .queueFamily, .none, false⟩
def readLds (l : MemLoc) (v : UInt64) : LaneEvent := ⟨.read l 4 v false, .workgroup, .makeVisible, false⟩
def writeLds (l : MemLoc) (v : UInt64) : LaneEvent := ⟨.write l 4 v false, .workgroup, .makeAvailable, false⟩
/-- `barrier()`. -/
def barrier : LaneEvent := ⟨.controlBarrier 0 .workgroup, .workgroup, ⟨264⟩, false⟩

/-! ## Tables -/

/-- Compare two functions on lanes by comparing their tables, which the kernel evaluates. -/
theorem of_table {n : Nat} {α : Type} {f g : Fin n → α} (h : (List.finRange n).map f = (List.finRange n).map g)
    (i : Fin n) : f i = g i := List.map_inj_left.mp h i (List.mem_finRange i)

/-- Positions and locations of the writes in a list of events. -/
def writesAt (l : List LaneEvent) : List (Nat × MemLoc) :=
  l.zipIdx.filterMap fun (e, p) => (writeOf e.kind).map fun x => (p, x.1)

theorem mem_writesAt {es : List LaneEvent} {p : Nat} {e : LaneEvent} {l : MemLoc} {w : Nat} {v : UInt64}
    (h : es[p]? = some e) (hw : writeOf e.kind = some (l, w, v)) : (p, l) ∈ writesAt es := by
  simp only [writesAt, List.mem_filterMap]
  exact ⟨(e, p), List.mem_zipIdx_iff_getElem?.mpr h, by simp [hw]⟩

/-- The run of a lane ends in one way: with the events `laneRows` has found. -/
theorem rows_run {prog : Prog} {M : Mem} {dec : Results} {o : Nat → Oracle} {th : Thread} {K K' : Nat}
    {r : Thread × List LaneEvent} {es : List LaneEvent} {l : List ((Dyn × Nat) × Nat)}
    (h : laneRows prog M dec o K th = some (false, es, l))
    (h' : laneN prog M dec o K' th = some r) (hf' : r.1.running = false) : r.2 = es := by
  obtain ⟨⟨th', h1, hf⟩, -⟩ := laneRows_spec h
  rcases laneN_final h1 hf h' with h3 | h3
  · rw [h3.2] at hf'; cases hf'
  · rw [h3.2]

/-! ## Host buffers -/

theorem mem_cells {D : Dispatch} {sc : StorageClass} {bi : Nat} {cs : List (Option (BitVec 64))}
    (hb : Buffer.ofWords sc bi (D.hostTy bi) cs ∈ D.mem) (hv : Dispatch.hostVisible sc = true)
    (ht : ∀ v, some v ∈ cs → (D.hostTy bi).trunc v = v) {i : Nat} {c : Option (BitVec 64)} (hi : cs[i]? = some c) :
    (⟨sc, bi, i * (D.hostTy bi).bytes⟩, (D.hostTy bi).bytes, c.map (⟨·⟩)) ∈ D.cells := by
  simp only [Dispatch.cells, List.mem_flatMap, List.mem_filter, List.mem_map]
  refine ⟨_, ⟨hb, hv⟩, (i * (D.hostTy bi).bytes, c.map (⟨·⟩)), ?_, rfl⟩
  have he := elements_ofWords (sc := sc) (bi := bi) ht
  simp only [Buffer.ofWords] at he ⊢
  rw [he, List.mem_map]
  exact ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩

/-! ## Sums -/

theorem sum_append {w : Nat} (l l' : List (BitVec w)) : (l ++ l').sum = l.sum + l'.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih, BitVec.add_assoc]

theorem sum_toBitVec (l : List UInt32) : l.sum.toBitVec = (l.map (·.toBitVec)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.sum_cons, List.map_cons, UInt32.toBitVec_add, ih]

theorem foldRes_iAdd {n : Nat} {v : Fin n → BitVec 32} : ∀ (l : List (Fin n)) (a : BitVec 32),
    foldRes ReduceOp.iAdd.eval (.u32 a) (l.map fun j => .u32 (v j)) = .ok (.u32 (a + (l.map v).sum))
  | [], a => by simp [foldRes]
  | j :: l, a => by
    simp only [List.map_cons, foldRes, List.sum_cons]
    show foldRes _ (.u32 (a + v j)) _ = _
    rw [foldRes_iAdd l, BitVec.add_assoc]

/-- `OpGroupNonUniformIAdd` over all active lanes, or over those before the lane. -/
theorem group_iAdd {n : Nat} {act : Fin n → Bool} {args : Fin n → List Value} {v : Fin n → BitVec 32} (i : Fin n)
    (hi : act i = true) (h : ∀ j, act j = true → args j = [.scalar (.u32 (v j))]) (g : GroupOp)
    (hg : g = .reduce ∨ g = .exclusiveScan) : groupEval (.arith .iAdd g 0) act args i =
      .ok (.scalar (.u32 (((lanes act).filter fun j : Fin n => participates g 0 i.val j.val).map v).sum)) := by
  have h0 : ∀ j, act j = true → scalar0 args j = .ok (.u32 (v j)) := fun j hj => by
    simp only [scalar0, arg0, h j hj]; rfl
  have hc : collect (scalar0 args) ((lanes act).filter fun j : Fin n => participates g 0 i.val j.val) =
      .ok (((lanes act).filter fun j : Fin n => participates g 0 i.val j.val).map fun j => .u32 (v j)) :=
    collect_ok fun j hj => h0 j (mem_lanes.mp (List.mem_filter.mp hj).1)
  rcases hg with rfl | rfl <;>
    simp only [groupEval, h0 i hi, hc, reduceCtorEq, false_and, ite_false, Res.ok_bind, ReduceOp.identity, foldRes_iAdd] <;>
    simp

/-- **`OpGroupNonUniformIAdd` with `Reduce`** gives every lane the sum of the operands of the active lanes. -/
theorem reduce_iAdd {n : Nat} {act : Fin n → Bool} {args : Fin n → List Value} {v : Fin n → BitVec 32} (i : Fin n)
    (hi : act i = true) (h : ∀ j, act j = true → args j = [.scalar (.u32 (v j))]) :
    groupEval (.arith .iAdd .reduce 0) act args i = .ok (.scalar (.u32 ((lanes act).map v).sum)) := by
  have hl : ((lanes act).filter fun j : Fin n => participates .reduce 0 i.val j.val) = lanes act :=
    List.filter_eq_self.mpr fun _ _ => rfl
  rw [group_iAdd i hi h .reduce (.inl rfl), hl]

/-- **`OpGroupNonUniformIAdd` with `ExclusiveScan`** gives every lane the sum of the operands of the active lanes
before it. -/
theorem exclusiveScan_iAdd {n : Nat} {act : Fin n → Bool} {args : Fin n → List Value} {v : Fin n → BitVec 32} (i : Fin n)
    (hi : act i = true) (h : ∀ j, act j = true → args j = [.scalar (.u32 (v j))]) :
    groupEval (.arith .iAdd .exclusiveScan 0) act args i =
      .ok (.scalar (.u32 (((lanes act).filter fun j => decide (j < i)).map v).sum)) :=
  group_iAdd i hi h .exclusiveScan (.inr rfl)

#leanspv_verify_axioms reduce_iAdd
#leanspv_verify_axioms exclusiveScan_iAdd
#leanspv_verify_axioms mem_cells

end LeanSpv.Verify
