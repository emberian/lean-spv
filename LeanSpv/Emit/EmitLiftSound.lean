import LeanSpv.Emit.Kernel
import LeanSpv.Emit.WeldSound
import LeanSpv.Verify.Inhabited

/-!
# Binaries that do what their program does (`LeanSpv.Emit.EmitLiftSound`)

`emitSimtWords` emits a program as SPIR-V, and before it returns the words it reads them back: they have to decode, pass
the validator of the Vulkan environment, be structured and in SSA form, lift, and lift to the program itself up to names
(`welded`). What it returns therefore needs no trust in the emitter. `emitSimtWords_sound` lists what is known of the
words, `emitSimtWords_finishes` and `emitSimtWords_ends` carry statements about lanes of the program over to lanes of the
lifted binary.

The check can refuse. It accepts programs without subgroup instructions, barriers, `OpPhi` and shared variables; that it
accepts every one of them is not proved.
-/

namespace LeanSpv.Emit

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Binary LeanSpv.Verify
open LeanSpv.Lift (LiftedKernel BufferDesc)

/-- The storage buffers of an interface: descriptor set, binding and number. -/
def interfaceBuffers (i : Interface) : List (StorageClass × Nat × Nat × Nat) :=
  (i.preloads.filterMap fun
    | (_, .buffer n _) => some (.storageBuffer, 0, n, n)
    | _ => none).eraseDups

/-- The words read back are the program, with its interface, and `steady` if the program is. -/
def readsBack (i : Interface) (g : Prog) (k : LiftedKernel) : Bool :=
  welded (blockOrder g) i g k && (!steady g || steady k.prog) && k.localSize == i.localSize &&
    k.buffers.map (fun b => (b.sc, b.set, b.binding, b.index)) == interfaceBuffers i

/-- Emit a module and check it. -/
def emitSimtChecked (i : Interface) (g : Prog) (opts : Options := {}) : Except EmitError RawModule :=
  match emitSimtProg i g opts with
  | .error e => .error e
  | .ok m => match compile (encodeWords m) with
    | none => .error .invalid
    | some c => if readsBack i g c.kernel then .ok m else .error .notWelded

/-- The words of a checked module. -/
def emitSimtWords (i : Interface) (g : Prog) (opts : Options := {}) : Except EmitError (Array UInt32) :=
  (emitSimtChecked i g opts).map encodeWords

/-- The bytes of a checked module, little endian. -/
def emitSimtBytes (i : Interface) (g : Prog) (opts : Options := {}) : Except EmitError ByteArray :=
  (emitSimtChecked i g opts).map (encodeBytes .little)

/-- `c` is what the stages of `compile` make of the words `ws`, and it is the program `g` with the interface `i`. -/
structure Emitted (i : Interface) (g : Prog) (ws : Array UInt32) (c : Compiled) : Prop where
  ok        : c.Ok ws
  welded    : welded (blockOrder g) i g c.kernel = true
  steady    : steady g = true → steady c.kernel.prog = true
  localSize : c.kernel.localSize = i.localSize
  buffers   : c.kernel.buffers.map (fun b => (b.sc, b.set, b.binding, b.index)) = interfaceBuffers i

theorem emitSimtChecked_sound {i : Interface} {g : Prog} {opts : Options} {m : RawModule}
    (h : emitSimtChecked i g opts = .ok m) :
    ∃ c, Emitted i g (encodeWords m) c ∧ c.module = m ∧ ∀ e, decodeBytes (encodeBytes e m) = .ok (e, m) := by
  unfold emitSimtChecked at h
  split at h
  · cases h
  · rename_i _ hm
    split at h
    · cases h
    · rename_i c hc
      split at h
      · rename_i hr
        cases h
        simp only [readsBack, Bool.and_eq_true, beq_iff_eq] at hr
        have hv := emitSimtProg_valid hm
        have hok := compile_ok hc
        have hd := decodeWords_encodeWords m hv.1
        exact ⟨c, ⟨hok, hr.1.1.1, fun hg => by have := hr.1.1.2; rw [hg] at this; exact this, hr.1.2, hr.2⟩, Except.ok.inj (hok.decoded.symm.trans hd), hv.2.1⟩
      · cases h

/-- **What is emitted decodes, is a valid Vulkan module in SSA form with structured control flow, and lifts to the
program.** -/
theorem emitSimtWords_sound {i : Interface} {g : Prog} {opts : Options} {ws : Array UInt32}
    (h : emitSimtWords i g opts = .ok ws) : ∃ c, Emitted i g ws c := by
  unfold emitSimtWords at h
  cases hm : emitSimtChecked i g opts with
  | error => rw [hm] at h; cases h
  | ok m =>
    rw [hm] at h; cases h
    obtain ⟨c, hc, -⟩ := emitSimtChecked_sound hm
    exact ⟨c, hc⟩

theorem emitSimtBytes_sound {i : Interface} {g : Prog} {opts : Options} {bs : ByteArray}
    (h : emitSimtBytes i g opts = .ok bs) :
    ∃ m c, decodeBytes bs = .ok (.little, m) ∧ Emitted i g (encodeWords m) c ∧ c.module = m := by
  unfold emitSimtBytes at h
  cases hm : emitSimtChecked i g opts with
  | error => rw [hm] at h; cases h
  | ok m =>
    rw [hm] at h; cases h
    obtain ⟨c, hc, h1, h2⟩ := emitSimtChecked_sound hm
    exact ⟨m, c, h2 _, hc, h1⟩

variable {i : Interface} {g : Prog} {ws : Array UInt32} {c : Compiled} {q : Nat → Bool}

/-- A lane of the binary that runs alone ends as the lane of the program does. -/
theorem Emitted.finishes (h : Emitted i g ws c) (η : Inputs) {b : Cells} {P : Cells → Prop}
    (hf : Finishes q g (sourceStart i g η) b P) : Finishes q c.kernel.prog (kernelStart c.kernel η) b P :=
  welded_finishes h.welded η hf

/-- A lane of the binary ends whatever it loads, if the lane of the program does. -/
theorem Emitted.ends (h : Emitted i g ws c) (η : Inputs) {M : Mem} (he : Ends q g M (sourceStart i g η)) :
    Ends q c.kernel.prog M (kernelStart c.kernel η) := welded_ends h.welded η he

#leanspv_verify_axioms emitSimtWords_sound
#leanspv_verify_axioms emitSimtBytes_sound
#leanspv_verify_axioms Emitted.finishes
#leanspv_verify_axioms Emitted.ends

end LeanSpv.Emit
