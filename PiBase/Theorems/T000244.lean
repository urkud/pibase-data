module

public import Mathlib
public import PiBase.Lemmas.Network
public import PiBase.Properties.AlephSpace
public import PiBase.Properties.SigmaSpace

/-!
# T000244: $\aleph$-space ⇒ $\sigma$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\aleph$-space ⇒ $\sigma$-space -/
@[pibase topology T000244]
theorem sigmaSpace_of_alephSpace (X : Type*) [TopologicalSpace X] [AlephSpace X] :
    SigmaSpace X := by
  have : HasSigmaLocallyFiniteNetwork X := by
    obtain ⟨𝒩, h, hc⟩ := HasSigmaLocallyFiniteKNetwork.exists_kNetwork (X := X)
    exact ⟨⟨𝒩, h.isNetwork, hc⟩⟩
  exact {}

end PiBase
