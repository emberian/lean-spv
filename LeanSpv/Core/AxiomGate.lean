import Lean

/-!
# Standard-Axiom Verification Gate (`LeanSpv.Core.AxiomGate`)

Rejects any declaration whose transitive axiom footprint leaves
`{propext, Classical.choice, Quot.sound}` (`sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or custom axioms).
-/

namespace LeanSpv.Core

open Lean Elab Command in
elab "#leanspv_verify_axioms " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms declName
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    if !allowed.contains ax then
      throwError "Declaration `{declName}` depends on forbidden axiom `{ax}` (allowed: propext, Classical.choice, Quot.sound)"

end LeanSpv.Core
