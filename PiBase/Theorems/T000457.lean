module

public import Mathlib
public import PiBase.Properties.CorsonCompactSpace

/-!
# T000457: Corson compact ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Corson compact ⇒ Compact -/
@[pibase topology T000457]
theorem compactSpace_of_corsonCompactSpace (X : Type*) [TopologicalSpace X] [PiBase.CorsonCompactSpace X] :
    CompactSpace X :=
  inferInstance

end PiBase
