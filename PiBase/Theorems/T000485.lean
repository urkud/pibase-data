module

public import Mathlib
public import PiBase.Properties.ContinuumSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Lemmas.Continuum

/-!
# T000485: Continuum ⇒ $\sigma$-connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Continuum ⇒ $\sigma$-connected -/
@[pibase topology T000485]
theorem sigmaConnectedSpace_of_continuumSpace (X : Type*) [TopologicalSpace X] [ContinuumSpace X] :
    SigmaConnectedSpace X := by
  exact ⟨fun F hF hd hU ↦ subsingleton_of_compactSpace_of_preconnectedSpace F hF hd hU⟩

end PiBase
