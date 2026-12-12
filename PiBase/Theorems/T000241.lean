module

public import Mathlib
public import PiBase.Lemmas.Network
public import PiBase.Properties.AlephZeroSpace
public import PiBase.Properties.CosmicSpace

/-!
# T000241: $\aleph_0$-space ⇒ Cosmic
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\aleph_0$-space ⇒ Cosmic -/
@[pibase topology T000241]
theorem cosmicSpace_of_alephZeroSpace (X : Type*) [TopologicalSpace X] [AlephZeroSpace X] :
    CosmicSpace X := by
  have : HasCountableNetwork X := by
    obtain ⟨𝒩, h, hc⟩ := HasCountableKNetwork.exists_kNetwork (X := X)
    exact ⟨⟨𝒩, h.isNetwork, hc⟩⟩
  exact {}

end PiBase
