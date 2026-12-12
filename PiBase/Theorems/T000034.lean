module

public import Mathlib
public import PiBase.Lemmas.Network
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork

/-!
# T000034: Has a $\sigma$-locally finite $k$-network ⇒ Has a $\sigma$-locally finite network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $\sigma$-locally finite $k$-network ⇒ Has a $\sigma$-locally finite network

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T34/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000034]
theorem hasSigmaLocallyFiniteNetwork_of_hasSigmaLocallyFiniteKNetwork (X : Type*)
    [TopologicalSpace X] [HasSigmaLocallyFiniteKNetwork X] :
    HasSigmaLocallyFiniteNetwork X := by
  obtain ⟨𝒩, h, hσ⟩ := HasSigmaLocallyFiniteKNetwork.exists_kNetwork (X := X)
  exact ⟨𝒩, h.isNetwork, hσ⟩

end PiBase
