module

public import Mathlib
public import PiBase.Properties.HasCountableKNetwork
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork
public import PiBase.Lemmas.Network

/-!
# T000352: Has a countable $k$-network ⇒ Has a $\sigma$-locally finite $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a countable $k$-network ⇒ Has a $\sigma$-locally finite $k$-network -/
@[pibase topology T000352]
theorem hasSigmaLocallyFiniteKNetwork_of_hasCountableKNetwork (X : Type*) [TopologicalSpace X]
    [HasCountableKNetwork X] :
    HasSigmaLocallyFiniteKNetwork X := by
  obtain ⟨𝒩, h𝒩, hc⟩ := HasCountableKNetwork.exists_kNetwork (X := X)
  exact ⟨𝒩, h𝒩, isSigma_isLocallyFiniteFamily_of_countable hc⟩

end PiBase
