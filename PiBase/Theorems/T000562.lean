module

public import Mathlib
public import PiBase.Properties.HasCountableExtent

/-!
# T000562: Lindelöf ⇒ Has countable extent
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ⇒ Has countable extent -/
@[pibase topology T000562]
theorem hasCountableExtent_of_lindelofSpace (X : Type*) [TopologicalSpace X] [LindelofSpace X] :
    HasCountableExtent X := by
  refine ⟨fun D hD hDd => ?_⟩
  have : LindelofSpace D := isLindelof_iff_lindelofSpace.1 hD.isLindelof
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

end PiBase
