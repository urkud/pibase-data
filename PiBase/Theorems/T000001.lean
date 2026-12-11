module

public import Mathlib

/-!
# T000001: Compact ⇒ Countably compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ⇒ Countably compact -/
@[pibase topology T000001]
theorem countablyCompactSpace_of_compactSpace (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    CountablyCompactSpace X :=
  inferInstance

end PiBase
