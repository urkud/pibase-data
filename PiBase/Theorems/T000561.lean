module

public import Mathlib
public import PiBase.Properties.HasCountableExtent
public import PiBase.Properties.HasCountableSpread

/-!
# T000561: Has countable spread ⇒ Has countable extent
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable spread ⇒ Has countable extent -/
@[pibase topology T000561]
theorem hasCountableExtent_of_hasCountableSpread (X : Type*) [TopologicalSpace X]
    [HasCountableSpread X] :
    HasCountableExtent X := by
  exact ⟨fun D _ hD => HasCountableSpread.countable D hD⟩

end PiBase
