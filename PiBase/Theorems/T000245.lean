module

public import Mathlib

/-!
# T000245: Locally compact ⇒ Weakly locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally compact ⇒ Weakly locally compact -/
@[pibase topology T000245]
theorem weaklyLocallyCompactSpace_of_locallyCompactSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] :
    WeaklyLocallyCompactSpace X :=
  inferInstance

end PiBase
