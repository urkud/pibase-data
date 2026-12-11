module

public import Mathlib
public import PiBase.Properties.HomogeneousSpace

/-!
# T000204: Discrete ⇒ Homogeneous
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ Homogeneous -/
@[pibase topology T000204]
theorem homogeneousSpace_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    HomogeneousSpace X := by
  classical
  exact ⟨fun a b ↦ ⟨(Equiv.swap a b).toHomeomorphOfDiscrete, Equiv.swap_apply_left a b⟩⟩


end PiBase
