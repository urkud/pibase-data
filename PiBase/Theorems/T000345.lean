module

public import Mathlib
public import PiBase.Properties.HasGroupTopology

/-!
# T000345: Has a group topology ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a group topology ⇒ Completely regular -/
@[pibase topology T000345]
theorem completelyRegularSpace_of_hasGroupTopology (X : Type*) [TopologicalSpace X]
    [HasGroupTopology X] :
    CompletelyRegularSpace X := by
  obtain ⟨_, _⟩ := HasGroupTopology.exists_group (X := X)
  exact .of_exists_uniformSpace ⟨IsTopologicalGroup.rightUniformSpace X, rfl⟩

end PiBase
