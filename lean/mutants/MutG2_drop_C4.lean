/-
Mut-G2 Negative Control (`Constraint 4` removal mutant):
Attempting to prove `(4, 1)` realizability from `U3Spec` alone (dropping `SpecC4_CoveringOneHot`)
MUST fail Lean compilation cleanly because `witness41` satisfies `U3Spec` yet is unrealizable.
This file intentionally lives outside `lakefile.toml` `defaultTargets` and is verified via:
  `lake env lean mutants/MutG2_drop_C4.lean`  (expected exit code 1).
-/
import OddCarrier.MutG2

set_option autoImplicit false

namespace OddCarrierMutant

open OddCarrier

theorem mutant_drop_C4_realizable :
    ∀ p : Profile 4 1, U3Spec p → ∃ t : Term 4, RealizesR t p := by
  intro p hp
  exact ⟨assembleTerm (by decide : 0 < 4) p,
    assembleTerm_realizes (by decide : 0 < 4) (by decide : 0 < 1) p hp⟩

end OddCarrierMutant
