module

public import Mathlib

/-!
# T000183: First countable ⇒ Fréchet Urysohn
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ⇒ Fréchet Urysohn -/
@[pibase topology T000183]
theorem frechetUrysohnSpace_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] :
    FrechetUrysohnSpace X :=
  inferInstance

end PiBase
