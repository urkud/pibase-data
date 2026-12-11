module

public import Mathlib

/-!
# T000085: Discrete ⇒ Completely metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ Completely metrizable -/
@[pibase topology T000085]
theorem isCompletelyMetrizableSpace_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
  inferInstance

end PiBase
