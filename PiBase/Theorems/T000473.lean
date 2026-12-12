module

public import Mathlib
public import PiBase.Lemmas.WSpace
public import PiBase.Properties.WSpace

/-!
# T000473: First countable ⇒ W-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ⇒ W-space -/
@[pibase topology T000473]
theorem wSpace_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] :
    WSpace X := by
  exact WSpace.of_firstCountableTopology X

end PiBase
