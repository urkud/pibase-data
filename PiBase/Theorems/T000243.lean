module

public import Mathlib
public import PiBase.Lemmas.Network
public import PiBase.Properties.AlephSpace
public import PiBase.Properties.AlephZeroSpace

/-!
# T000243: $\aleph_0$-space ⇒ $\aleph$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\aleph_0$-space ⇒ $\aleph$-space -/
@[pibase topology T000243]
theorem alephSpace_of_alephZeroSpace (X : Type*) [TopologicalSpace X] [AlephZeroSpace X] :
    AlephSpace X := by
  have : HasSigmaLocallyFiniteKNetwork X := by
    obtain ⟨𝒩, h, hc⟩ := HasCountableKNetwork.exists_kNetwork (X := X)
    exact ⟨⟨𝒩, h, isSigma_isLocallyFiniteFamily_of_countable hc⟩⟩
  exact {}

end PiBase
