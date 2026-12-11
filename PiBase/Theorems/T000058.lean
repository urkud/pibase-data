module

public import Mathlib

/-!
# T000058: Weakly locally compact ⇒ $k_1$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ⇒ $k_1$-space -/
@[pibase topology T000058]
theorem compactlyCoherentSpace_of_weaklyLocallyCompactSpace (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] :
    CompactlyCoherentSpace X :=
  inferInstance

end PiBase
