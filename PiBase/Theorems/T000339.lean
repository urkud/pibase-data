module

public import Mathlib

/-!
# T000339: Spectral ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Spectral ⇒ Compact -/
@[pibase topology T000339]
theorem compactSpace_of_spectralSpace (X : Type*) [TopologicalSpace X] [SpectralSpace X] :
    CompactSpace X :=
  inferInstance

end PiBase
