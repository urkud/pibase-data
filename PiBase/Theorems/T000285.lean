module

public import Mathlib

/-!
# T000285: Alexandrov ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ⇒ First countable -/
@[pibase topology T000285]
theorem firstCountableTopology_of_alexandrovDiscrete (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] :
    FirstCountableTopology X :=
  inferInstance

end PiBase
