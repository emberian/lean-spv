import LeanSpv.Sbpf.Ssa
import LeanSpv.Verify.Inhabited

/-!
# Compiled sBPF accesses memory plainly (`LeanSpv.Sbpf.Steady`)

`compileSbpf_steady`: the loads and stores of a compiled program carry no memory semantics that a consistent execution
could not have, so that `Separate.inhabited` applies.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Simt LeanSpv.Verify

/-- Every instruction is `steady`. -/
def Calm (is : List Instr) : Prop := ∀ i ∈ is, Instr.steady i = true

theorem Calm.append {a b : List Instr} (ha : Calm a) (hb : Calm b) : Calm (a ++ b) := fun i h =>
  (List.mem_append.mp h).elim (ha i) (hb i)

theorem Calm.flatMap {α : Type} {l : List α} {f : α → List Instr} (h : ∀ a, Calm (f a)) : Calm (l.flatMap f) := fun i hi =>
  let ⟨a, _, ha⟩ := List.mem_flatMap.mp hi
  h a i ha

theorem Calm.of_all {is : List Instr} (h : is.all Instr.steady = true) : Calm is := List.all_eq_true.mp h

theorem insn_calm (x : Ctx) (n : Nat) (live : Id) (i : SbpfInsn) : Calm (insnCode x n live i) := by
  cases i with
  | alu w op d src => cases w <;> cases op <;> cases src <;> exact .of_all rfl
  | be w d => cases w <;> exact .of_all rfl
  | lddw d v => exact .of_all rfl
  | load w d b off => cases w <;> exact .of_all rfl
  | store w b off src => cases w <;> cases src <;> exact .of_all rfl
  | spill k r | fill d k =>
    simp only [insnCode]; split
    · exact .of_all rfl
    · exact .of_all rfl
  | trap => exact .of_all rfl

theorem body_calm (x : Ctx) : ∀ (is : List SbpfInsn) (n : Nat) (live : Id), Calm (bodyCode x n live is)
  | [], _, _ => .of_all rfl
  | i :: is, n, live => (insn_calm x n live i).append (body_calm x is _ _)

theorem pay_calm (x : Ctx) (n : Nat) (b : SbpfBlock) : Calm (payCode x n b) := by
  unfold payCode; split <;> exact .of_all rfl

theorem term_calm (x : Ctx) (n : Nat) (live : Id) (t : SbpfTerm) : Calm (termCode x n live t) := by
  cases t with
  | exit => exact .flatMap fun _ => .of_all rfl
  | jmp t => exact .of_all rfl
  | br c d src t f =>
    simp only [termCode]
    cases x.drain.first t f <;> cases src <;> cases c <;> exact .of_all rfl

theorem prologue_calm (x : Ctx) (n : Nat) : Calm (prologue x n) := by
  refine .append (.append (fun i hi => ?_) (.of_all rfl)) (.flatMap fun _ => .of_all rfl)
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hi
  rfl

theorem blocks_calm (x : Ctx) : ∀ (bs : List SbpfBlock) (n : Nat), ∀ b ∈ lowerBlocks x n bs, Calm b.body
  | [], _, _, h => by cases h
  | b :: bs, n, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [lowerBlock]
      refine .append ?_ (((pay_calm x _ b).append (body_calm x _ _ _)).append (term_calm x _ _ _))
      split
      · exact prologue_calm x n
      · exact .of_all rfl
    · exact blocks_calm x bs _ c h

theorem compileSbpf_steady (p : SbpfCfgProg) : steady (compileSbpfWave32 p) = true := by
  simp only [steady, Vulkan.allInstrs, List.all_eq_true]
  exact fun b hb => blocks_calm (ctx p) p.blocks _ b hb

#leanspv_verify_axioms compileSbpf_steady

end LeanSpv.Sbpf
