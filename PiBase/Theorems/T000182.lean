module

public import Mathlib
public import PiBase.Properties.AlephSpace
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork

/-!
# T000182: $\aleph$-space ⇒ Has a $\sigma$-locally finite $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\aleph$-space ⇒ Has a $\sigma$-locally finite $k$-network -/
@[pibase topology T000182]
theorem hasSigmaLocallyFiniteKNetwork_of_alephSpace (X : Type*) [TopologicalSpace X] [PiBase.AlephSpace X] :
    PiBase.HasSigmaLocallyFiniteKNetwork X :=
  inferInstance

end PiBase
