module

public import Mathlib

/-!
# T000064: Locally path connected ⇒ Locally connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally path connected ⇒ Locally connected -/
@[pibase topology T000064]
theorem locallyConnectedSpace_of_locallyPathConnectedSpace (X : Type*) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] :
    LocallyConnectedSpace X :=
  inferInstance

end PiBase
