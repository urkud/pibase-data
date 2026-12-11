module

public import Mathlib

/-!
# T000254: Hereditarily Lindelöf ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily Lindelöf ⇒ Lindelöf -/
@[pibase topology T000254]
theorem lindelofSpace_of_hereditarilyLindelofSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyLindelofSpace X] :
    LindelofSpace X :=
  inferInstance

end PiBase
