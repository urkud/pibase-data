module

public import Mathlib
public import PiBase.Properties.SoberSpace

/-!
# T000176: Spectral ⇒ Sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Spectral ⇒ Sober -/
@[pibase topology T000176]
theorem soberSpace_of_spectralSpace (X : Type*) [TopologicalSpace X] [SpectralSpace X] :
    SoberSpace X :=
  ⟨⟩

end PiBase
