module

public import Mathlib

/-!
# T000106: Lindelöf ∧ Countably compact ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ∧ Countably compact ⇒ Compact -/
@[pibase topology T000106]
theorem compactSpace_of_lindelofSpace_of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [LindelofSpace X] [CountablyCompactSpace X] :
    CompactSpace X :=
  LindelofSpace.compactSpace

end PiBase
