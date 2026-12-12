module

public import Mathlib
public import PiBase.Properties.HasCountableSpread

/-!
# T000276: Hereditarily Lindelöf ⇒ Has countable spread
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily Lindelöf ⇒ Has countable spread -/
@[pibase topology T000276]
theorem hasCountableSpread_of_hereditarilyLindelofSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyLindelofSpace X] :
    HasCountableSpread X := by
  exact ⟨fun D hD => (HereditarilyLindelofSpace.isLindelof D).countable hD⟩

end PiBase
