module

public import Mathlib

/-!
# T000264: Metrizable ⇒ Pseudometrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ⇒ Pseudometrizable -/
@[pibase topology T000264]
theorem pseudoMetrizableSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    TopologicalSpace.PseudoMetrizableSpace X :=
  inferInstance

end PiBase
