module

public import Mathlib

/-!
# T000201: Separable ∧ Completely metrizable ⇒ Polish
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separable ∧ Completely metrizable ⇒ Polish -/
@[pibase topology T000201]
theorem polishSpace_of_separableSpace_of_isCompletelyMetrizableSpace (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    PolishSpace X :=
  inferInstance

end PiBase
