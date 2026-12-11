module

public import Mathlib

/-!
# T000251: Indiscrete ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Compact -/
@[pibase topology T000251]
theorem compactSpace_of_indiscreteTopology (X : Type*) [TopologicalSpace X] [IndiscreteTopology X] :
    CompactSpace X :=
  inferInstance

end PiBase
