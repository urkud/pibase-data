module

public import Mathlib
public import PiBase.Properties.HasCountableSpread
public import PiBase.Properties.HereditarilySeparableSpace

/-!
# T000560: Hereditarily separable ⇒ Has countable spread
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily separable ⇒ Has countable spread -/
@[pibase topology T000560]
theorem hasCountableSpread_of_hereditarilySeparableSpace (X : Type*) [TopologicalSpace X]
    [HereditarilySeparableSpace X] :
    HasCountableSpread X := by
  refine ⟨fun D hD => ?_⟩
  have : SeparableSpace D := HereditarilySeparableSpace.separableSpace D
  exact countable_coe_iff.1 (separableSpace_iff_countable.1 ‹_›)

end PiBase
