module

public import Mathlib

/-!
# T000652: Noetherian ⇒ Locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ⇒ Locally compact -/
@[pibase topology T000652]
theorem locallyCompactSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    LocallyCompactSpace X :=
  inferInstance

end PiBase
