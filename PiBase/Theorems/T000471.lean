module

public import Mathlib
public import PiBase.Properties.EmbedsInWGroup
public import PiBase.Properties.HasGroupTopology
public import PiBase.Properties.WSpace

/-!
# T000471: Has a group topology ∧ W-space ⇒ Embeds in a topological $W$-group
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a group topology ∧ W-space ⇒ Embeds in a topological $W$-group -/
@[pibase topology T000471]
theorem embedsInWGroup_of_hasGroupTopology_of_wSpace (X : Type*) [TopologicalSpace X]
    [HasGroupTopology X] [WSpace X] :
    EmbedsInWGroup X := by
  exact ⟨X, inferInstance, inferInstance, inferInstance, id, .id⟩

end PiBase
