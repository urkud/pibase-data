module

public import Mathlib
public import PiBase.Properties.HasGroupTopology

/-!
# T000346: Has a group topology ⇒ ¬Empty
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a group topology ⇒ ¬Empty -/
@[pibase topology T000346]
theorem not_isEmpty_of_hasGroupTopology (X : Type*) [TopologicalSpace X] [HasGroupTopology X] :
    ¬IsEmpty X := by
  obtain ⟨_, _⟩ := HasGroupTopology.exists_group (X := X)
  exact not_isEmpty_of_nonempty X

end PiBase
