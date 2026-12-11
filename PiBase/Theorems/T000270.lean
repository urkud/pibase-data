module

public import Mathlib

/-!
# T000270: Second countable ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Second countable ⇒ First countable -/
@[pibase topology T000270]
theorem firstCountableTopology_of_secondCountableTopology (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    FirstCountableTopology X :=
  inferInstance

end PiBase
