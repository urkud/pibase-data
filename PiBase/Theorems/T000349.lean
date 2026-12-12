module

public import Mathlib
public import PiBase.Properties.HomogeneousSpace

/-!
# T000349: Indiscrete ⇒ Homogeneous
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Homogeneous -/
@[pibase topology T000349]
theorem homogeneousSpace_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] :
    HomogeneousSpace X := by
  classical
  exact ⟨fun a b ↦ ⟨⟨Equiv.swap a b, continuous_of_indiscreteTopology,
    continuous_of_indiscreteTopology⟩, by simp⟩⟩

end PiBase
