module

public import Mathlib

/-!
# T000189: Finite ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Second countable -/
@[pibase topology T000189]
theorem secondCountableTopology_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    SecondCountableTopology X :=
  inferInstance

end PiBase
