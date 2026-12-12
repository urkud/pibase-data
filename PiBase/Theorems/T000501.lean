module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000501: First countable ∧ $T_1$ ⇒ Has points $G_\delta$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ∧ $T_1$ ⇒ Has points $G_\delta$ -/
@[pibase topology T000501]
theorem hasGDeltaPoints_of_firstCountableTopology_of_t1Space (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] [T1Space X] :
    HasGDeltaPoints X := by
  exact ⟨IsGδ.singleton⟩

end PiBase
