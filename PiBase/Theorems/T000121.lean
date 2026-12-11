module

public import Mathlib

/-!
# T000121: Compact ⇒ $\\sigma$-compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ⇒ $\\sigma$-compact -/
@[pibase topology T000121]
theorem sigmaCompactSpace_of_compactSpace (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    SigmaCompactSpace X :=
  inferInstance

end PiBase
