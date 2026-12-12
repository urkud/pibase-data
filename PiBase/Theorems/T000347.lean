module

public import Mathlib
public import PiBase.Properties.HasGroupTopology
public import PiBase.Properties.HomogeneousSpace

/-!
# T000347: Has a group topology ⇒ Homogeneous
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a group topology ⇒ Homogeneous -/
@[pibase topology T000347]
theorem homogeneousSpace_of_hasGroupTopology (X : Type*) [TopologicalSpace X] [HasGroupTopology X] :
    HomogeneousSpace X := by
  obtain ⟨_, _⟩ := HasGroupTopology.exists_group (X := X)
  exact ⟨fun a b ↦ ⟨Homeomorph.mulLeft (b * a⁻¹), by simp⟩⟩

end PiBase
