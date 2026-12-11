module

public import Mathlib

/-!
# T000450: Indiscrete ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Second countable -/
@[pibase topology T000450]
theorem secondCountableTopology_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] :
    SecondCountableTopology X :=
  inferInstance

end PiBase
