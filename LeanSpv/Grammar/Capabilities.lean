import LeanSpv.Grammar.Generated.Params

/-!
# Capabilities a module declares, directly and by implication

Declaring a capability declares everything it `implies`, transitively: `Tessellation` declares
`Shader`, which declares `Matrix`. `closure` computes that set; `mem_closure` says it is exactly
the least one closed under implication.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace LeanSpv.Grammar.Capability

/-- `c` is declared by a module whose `OpCapability` instructions name `ds`. -/
inductive Declared (ds : List Capability) : Capability → Prop where
  | direct {c : Capability} (h : c ∈ ds) : Declared ds c
  | implied {c d : Capability} (h : Declared ds c) (hd : d ∈ c.implies) : Declared ds d

/-- What `c` implies in at most `n` steps, with `c` itself. -/
def upTo : Nat → Capability → List Capability
  | 0, c => [c]
  | n + 1, c => c :: c.implies.flatMap (upTo n)

/-- Steps enough for every implication chain of the grammar. -/
def depth : Nat := 6

theorem mem_upTo_self (n : Nat) (c : Capability) : c ∈ upTo n c := by
  cases n <;> simp [upTo]

/-- `depth` is enough: one more step from anywhere adds nothing. -/
theorem upTo_depth_closed (c : Capability) :
    ((upTo depth c).all fun d => d.implies.all fun e => (upTo depth c).contains e) = true := by
  cases c <;> rfl

def closure (ds : List Capability) : List Capability := ds.flatMap (upTo depth)

theorem declared_of_mem_upTo {ds : List Capability} {n : Nat} {c d : Capability}
    (hc : Declared ds c) (h : d ∈ upTo n c) : Declared ds d := by
  induction n generalizing c with
  | zero => simp only [upTo, List.mem_singleton] at h; exact h ▸ hc
  | succ n ih =>
    simp only [upTo, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨e, he, hd⟩
    · exact hc
    · exact ih (hc.implied he) hd

theorem mem_closure {ds : List Capability} {c : Capability} : c ∈ closure ds ↔ Declared ds c := by
  constructor
  · intro h
    obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp h
    exact declared_of_mem_upTo (.direct hd) hc
  · intro h
    induction h with
    | direct h => exact List.mem_flatMap.mpr ⟨_, h, mem_upTo_self _ _⟩
    | implied _ he ih =>
      obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp ih
      refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
      have := List.all_eq_true.mp (List.all_eq_true.mp (upTo_depth_closed d) _ hc) _ he
      simpa using this

#leanspv_verify_axioms mem_closure

end LeanSpv.Grammar.Capability
