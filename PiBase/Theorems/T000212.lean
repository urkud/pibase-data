module

public import Mathlib

/-!
# T000212: Countable ∧ First countable ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ First countable ⇒ Second countable -/
@[pibase topology T000212]
theorem secondCountableTopology_of_countable_of_firstCountableTopology (X : Type*)
    [TopologicalSpace X] [Countable X] [FirstCountableTopology X] :
    SecondCountableTopology X :=
  inferInstance

end PiBase
