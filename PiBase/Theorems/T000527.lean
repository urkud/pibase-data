module

public import Mathlib

/-!
# T000527: Spectral ⇒ Locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Spectral ⇒ Locally compact -/
@[pibase topology T000527]
theorem locallyCompactSpace_of_spectralSpace (X : Type*) [TopologicalSpace X] [SpectralSpace X] :
    LocallyCompactSpace X :=
  inferInstance

end PiBase
