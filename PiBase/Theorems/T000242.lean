module

public import Mathlib
public import PiBase.Lemmas.Network
public import PiBase.Properties.CosmicSpace
public import PiBase.Properties.SigmaSpace

/-!
# T000242: Cosmic ⇒ $\sigma$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cosmic ⇒ $\sigma$-space -/
@[pibase topology T000242]
theorem sigmaSpace_of_cosmicSpace (X : Type*) [TopologicalSpace X] [CosmicSpace X] :
    SigmaSpace X := by
  have : HasSigmaLocallyFiniteNetwork X := by
    obtain ⟨𝒩, h, hc⟩ := HasCountableNetwork.exists_network (X := X)
    exact ⟨⟨𝒩, h, isSigma_isLocallyFiniteFamily_of_countable hc⟩⟩
  exact {}

end PiBase
