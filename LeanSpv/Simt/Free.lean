import LeanSpv.Simt.Straight
import LeanSpv.Vulkan.Trace

/-!
# Lanes that finish whatever they load (`LeanSpv.Simt.Free`)

`Ends q prog M th`: whatever values its loads from shared memory return, the lane runs to its end without
undefined behaviour, and accesses only words `i` of the storage buffer with `q i`. This is what
`MemMode.free` asks of a lane before the memory model restricts the values.
-/

namespace LeanSpv.Simt

open LeanSpv.Core LeanSpv.Cfg

inductive Ends (q : Nat → Bool) (prog : Prog) (M : Mem) : Thread → Prop where
  | stop {th : Thread} : th.running = false → Ends q prog M th
  | step {th : Thread} : th.running = true → (r : Oracle → Thread × Mem × List Proto) →
      (∀ rv, laneExec prog .free rv th M = .ok (r rv)) → (∀ rv, ∀ e ∈ (r rv).2.2, OwnEvent q e.1) →
      (∀ rv, Ends q prog M ((r rv).1.bump (r rv).2.2)) → Ends q prog M th

/-- Instructions that involve no other lane, and touch shared memory only by loading or storing one integer. -/
def Instr.plain : Instr → Bool
  | .group .. | .controlBarrier .. | .memoryBarrier .. | .atomicRmw .. | .atomicCompareExchange .. | .loadComposite ..
  | .storeComposite .. | .copyMemory .. | .arrayLength .. | .call .. => false
  | _ => true

def plainProg (prog : Prog) : Bool := prog.blocks.all fun b => b.body.all Instr.plain

theorem LStep.of_agree {q : Nat → Bool} {prog : Prog} {a b : Thread} {c c' d : Cells} (h : LStep q prog a c b d)
    (hc : Agree q c c') : LStep q prog a c' b d :=
  fun x hx rv => h x ⟨hx.len.trans hc.len, fun i hi => (hx.own i hi).trans (hc.own i hi)⟩ rv

theorem elemBytes_inj {a b : Option (BitVec 64)} (h : elemBytes .u64 a = elemBytes .u64 b) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some w => simp [elemBytes, ElemTy.bytes, List.replicate, leBytes] at h
  | some v => cases b with
    | none => simp [elemBytes, ElemTy.bytes, List.replicate, leBytes] at h
    | some w =>
      have := congrArg initialized h
      simp only [elemBytes, initialized_map_some, Option.some.injEq] at this
      have := congrArg ofLeBytes this
      rw [ofLeBytes_leBytes, ofLeBytes_leBytes, ElemTy.trunc_u64, ElemTy.trunc_u64] at this
      rw [this]

/-- A buffer of words determines them. -/
theorem ssbo_inj : ∀ {c d : Cells}, ssbo c = ssbo d → c = d := by
  have key : ∀ {c d : Cells}, c.flatMap (elemBytes .u64) = d.flatMap (elemBytes .u64) → c = d := by
    intro c
    induction c with
    | nil =>
      intro d h
      have := congrArg List.length h
      rw [flatMap_elemBytes_length, flatMap_elemBytes_length] at this
      cases d with
      | nil => rfl
      | cons => simp [ElemTy.bytes] at this
    | cons a c ih =>
      intro d h
      cases d with
      | nil =>
        have := congrArg List.length h
        rw [flatMap_elemBytes_length, flatMap_elemBytes_length] at this
        simp [ElemTy.bytes] at this
      | cons b d =>
        rw [List.flatMap_cons, List.flatMap_cons] at h
        obtain ⟨h1, h2⟩ := List.append_inj h (by rw [elemBytes_length, elemBytes_length])
        rw [elemBytes_inj h1, ih h2]
  intro c d h
  simp only [ssbo, Buffer.ofWords, List.cons.injEq, Buffer.mk.injEq, true_and, and_true] at h
  exact key h

/-- Words are 64 bits wide: the size of the buffer. -/
theorem ssbo_length (c : Cells) : (ssbo c).map (·.bytes.length) = [8 * c.length] := by
  simp only [ssbo, List.map_cons, List.map_nil, Buffer.ofWords_length, ElemTy.bytes]

end LeanSpv.Simt
