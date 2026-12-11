module

public import Mathlib

/-!
# T000077: Completely metrizable ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Completely metrizable ⇒ Metrizable -/
@[pibase topology T000077]
theorem metrizableSpace_of_isCompletelyMetrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    TopologicalSpace.MetrizableSpace X :=
  inferInstance

end PiBase
