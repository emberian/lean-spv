import LeanSpv.Binary.ValidateComplete
import LeanSpv.Verify.FastCompile

/-!
# Fully valid binaries (`LeanSpv.Verify.Validated`)

`Validates ws` says that `validateVulkanComplete` accepts the words of a binary, and with that everything its soundness
theorem lists. `Validates.of_list` evaluates the validator in the kernel, reading the words once from a list.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Binary LeanSpv.Lift

/-- `ws` is a module that satisfies every rule of the complete validator. -/
def Validates (ws : Array UInt32) : Prop :=
  ∃ m r, decodeWords ws = .ok m ∧ validateVulkanComplete m = .ok r ∧ ValidVulkanComplete m r.view

/-- Has a check passed? -/
def passed {ε : Type} : Except ε Unit → Bool
  | .ok () => true
  | .error _ => false

theorem passed_ok {ε : Type} : ∀ {x : Except ε Unit}, passed x = true → x = .ok ()
  | .ok (), _ => rfl
  | .error _, h => by cases h

def validatesList (ws : List UInt32) : Bool := match viewList ws with
  | none => false
  | some (_, v) => passed (checkView v) && vulkanOk v && passed (checkSsaAndCfg v) &&
    let Γ := TypeEnv.ofView v
    passed (checkTyping Γ v) && passed (checkInterface Γ v)

theorem Validates.of_list {ws : Array UInt32} (h : validatesList ws.toList = true) : Validates ws := by
  unfold validatesList at h
  split at h
  · cases h
  rename_i m v h1
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5, h6⟩ := h
  obtain ⟨h7, h8⟩ := viewList_spec h1
  have hv : validateVulkanComplete m = .ok ⟨m, v, .ofView v⟩ := by
    unfold validateVulkanComplete
    rw [validateVulkan_of (h8 (passed_ok h2)) h3]
    simp only [passed_ok h4, passed_ok h5, passed_ok h6]
  exact ⟨m, _, h7, hv, (validateVulkanComplete_sound hv).2.2⟩

#leanspv_verify_axioms Validates.of_list

end LeanSpv.Verify
