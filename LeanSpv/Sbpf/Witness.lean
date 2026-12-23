import LeanSpv.Sbpf.Soundness

/-!
# A divergent program, end to end (`LeanSpv.Sbpf.Witness`)

`pack` lays out the records of any number of workgroups. `divergent` sends lanes 0 to 11 into one
branch and the others into the other, where the divisor of every fourth lane is zero.
`divergent_runs`: the compiled program has a complete execution, and its results are the values below.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Simt

/-- The buffer for workgroups `0 … n - 1`; `inputs g u` is the input of lane `u` in workgroup `g`. -/
def pack (p : SbpfCfgProg) (n : Nat) (inputs : Nat → Nat → SbpfInit) : Cells :=
  (List.range (n * p.fields * 32)).map fun i =>
    some ((inputs (i / 32 / p.fields) (i % 32)).field (i / 32 % p.fields))

theorem pack_loaded {p : SbpfCfgProg} {n g : Nat} {inputs : Nat → Nat → SbpfInit} (hg : g < n)
    (hn : n * p.fields * 32 ≤ 2 ^ 32) : Loaded p g (fun u => inputs g u) (pack p n inputs) := by
  have hle : (g + 1) * p.fields * 32 ≤ n * p.fields * 32 :=
    Nat.mul_le_mul_right 32 (Nat.mul_le_mul_right _ hg)
  refine ⟨by simpa [pack] using hle, by simpa [pack] using hn, fun u k hk => ?_⟩
  have hlt := Nat.lt_of_lt_of_le (slot_lt (g := g) u.isLt hk) hle
  have h1 : slot p g u k % 32 = u := by simp only [slot]; omega
  have h2 : slot p g u k / 32 = g * p.fields + k := by simp only [slot]; omega
  have h3 : (g * p.fields + k) / p.fields = g := by
    rw [Nat.mul_comm, Nat.mul_add_div (fields_pos p), Nat.div_eq_of_lt hk, Nat.add_zero]
  have h4 : (g * p.fields + k) % p.fields = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp only [pack, List.getElem?_map, List.getElem?_range hlt, Option.map_some, h1, h2, h3, h4]

/-- `if r1 > 11 { r0 = r2 / r3; r0 <<= r1 } else { r0 = r1 * 3; *(u64 *)(r10 + 8) = r0 }` -/
def divergent : SbpfCfgProg where
  memWords := 2
  blocks := [
    { label := 10, merge := .selectionMerge 13, term := .br .jgt 1 (.imm 11) 11 12 },
    { label := 11, body := [.alu .w64 .mov 0 (.reg 2), .alu .w64 .div 0 (.reg 3), .alu .w64 .lsh 0 (.reg 1)],
      term := .jmp 13 },
    { label := 12, body := [.alu .w64 .mov 0 (.reg 1), .alu .w64 .mul 0 (.imm 3), .store .u64 10 8 (.reg 0)],
      term := .jmp 13 },
    { label := 13, term := .exit }]

/-- Lane `u`: `r1 = u`, `r2 = 1000`, `r3 = u % 4`, `r10` the start of the window, 20 compute units. -/
def divergentInput (u : Nat) : SbpfInit where
  regs r := match r with
    | 1 => BitVec.ofNat 64 u
    | 2 => 1000
    | 3 => BitVec.ofNat 64 (u % 4)
    | 10 => 0x200000000
    | _ => 0
  mem _ := 0
  cu := 20

theorem divergent_wellFormed : divergent.WellFormed := by decide +kernel

/-- `(r0, word 1 of the window, compute units, status)` of a state. -/
def summary (s : SbpfState) : Nat × Nat × Nat × Nat :=
  (s.regs 0 |>.toNat, s.mem 1 |>.toNat, s.cu.toNat, s.status.toNat)

/-- Lanes 3 and 13 take different branches and finish; lanes 12 and 16 divide by zero and keep the `r0`
they had. -/
theorem divergent_eval :
    summary (eval divergent (divergentInput 3)) = (9, 9, 14, 0) ∧
    summary (eval divergent (divergentInput 13)) = (1000 <<< 13, 0, 14, 0) ∧
    summary (eval divergent (divergentInput 12)) = (1000, 0, 15, 2) ∧
    summary (eval divergent (divergentInput 16)) = (1000, 0, 15, 2) := by decide +kernel

/-- The compiled program runs to completion, and lanes 3, 13, 12 and 16 leave these `r0` and status
values in their records. -/
theorem divergent_runs : ∃ tr s' c',
    Exec SSO {} (compileSbpfWave32 divergent)
      (initState divergent 0 (pack divergent 1 fun _ => divergentInput)) tr s' ∧
    s'.core.done ∧ s'.core.ub = none ∧ s'.core.mem = ssbo c' ∧
    c'[slot divergent 0 3 0]? = some (some 9) ∧ c'[slot divergent 0 3 13]? = some (some 0) ∧
    c'[slot divergent 0 13 0]? = some (some 8192000) ∧ c'[slot divergent 0 13 13]? = some (some 0) ∧
    c'[slot divergent 0 12 0]? = some (some 1000) ∧ c'[slot divergent 0 12 13]? = some (some 2) ∧
    c'[slot divergent 0 16 0]? = some (some 1000) ∧ c'[slot divergent 0 16 13]? = some (some 2) := by
  have hl : Loaded divergent 0 (fun u => divergentInput u) (pack divergent 1 fun _ => divergentInput) :=
    pack_loaded (p := divergent) (n := 1) (g := 0) (inputs := fun _ => divergentInput) (by decide) (by decide)
  obtain ⟨tr, s', he, hd⟩ := compileSbpf_completes divergent_wellFormed.toRunnable hl (env := {}) rfl .nil
  obtain ⟨c', hm, -, hr, -⟩ := compileSbpf_refines_sbpf divergent_wellFormed.toRunnable hl (env := {}) rfl he hd
  have r := fun (u : Fin 32) (k : Nat) (hk : k < divergent.fields) => hr u k hk
  refine ⟨tr, s', c', he, hd, compileSbpf_safe_sso divergent_wellFormed.toRunnable hl rfl tr s' he, hm,
    (r 3 0 (by decide)).trans ?_, (r 3 13 (by decide)).trans ?_, (r 13 0 (by decide)).trans ?_,
    (r 13 13 (by decide)).trans ?_, (r 12 0 (by decide)).trans ?_, (r 12 13 (by decide)).trans ?_,
    (r 16 0 (by decide)).trans ?_, (r 16 13 (by decide)).trans ?_⟩ <;> decide +kernel

#leanspv_verify_axioms pack_loaded
#leanspv_verify_axioms divergent_wellFormed
#leanspv_verify_axioms divergent_eval
#leanspv_verify_axioms divergent_runs

end LeanSpv.Sbpf
