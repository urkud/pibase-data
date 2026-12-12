module

public import Mathlib
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000218: Discrete ⇒ Locally finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ Locally finite -/
@[pibase topology T000218]
theorem locallyFiniteSpace_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    LocallyFiniteSpace X := by
  exact ⟨fun x ↦ ⟨{x}, by simp, finite_singleton x⟩⟩


end PiBase
