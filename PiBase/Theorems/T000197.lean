module

public import Mathlib
public import PiBase.Properties.AlephSpace
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork

/-!
# T000197: Has a $\sigma$-locally finite $k$-network ∧ $T_3$ ⇒ $\aleph$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $\sigma$-locally finite $k$-network ∧ $T_3$ ⇒ $\aleph$-space -/
@[pibase topology T000197]
theorem alephSpace_of_hasSigmaLocallyFiniteKNetwork_of_t3Space (X : Type*) [TopologicalSpace X]
    [HasSigmaLocallyFiniteKNetwork X] [T3Space X] :
    AlephSpace X :=
  ⟨⟩

end PiBase
