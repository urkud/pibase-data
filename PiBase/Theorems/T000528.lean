module

public import Mathlib
public import PiBase.Properties.SoberSpace

/-!
# T000528: Noetherian ∧ Sober ⇒ Spectral
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ∧ Sober ⇒ Spectral -/
@[pibase topology T000528]
theorem spectralSpace_of_noetherianSpace_of_soberSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [SoberSpace X] :
    SpectralSpace X :=
  ⟨⟩

end PiBase
