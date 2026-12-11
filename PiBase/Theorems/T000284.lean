module

public import Mathlib

/-!
# T000284: Alexandrov ⇒ Locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ⇒ Locally compact -/
@[pibase topology T000284]
theorem locallyCompactSpace_of_alexandrovDiscrete (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] :
    LocallyCompactSpace X :=
  inferInstance

end PiBase
