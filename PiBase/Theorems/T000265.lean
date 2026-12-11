module

public import Mathlib

/-!
# T000265: Pseudometrizable ∧ $T_0$ ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudometrizable ∧ $T_0$ ⇒ Metrizable -/
@[pibase topology T000265]
theorem metrizableSpace_of_pseudoMetrizableSpace_of_t0Space (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [T0Space X] :
    TopologicalSpace.MetrizableSpace X :=
  inferInstance

end PiBase
