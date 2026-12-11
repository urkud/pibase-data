module

public import Mathlib
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork
public import PiBase.Properties.SigmaSpace

/-!
# T000147: $\sigma$-space ⇒ Has a $\sigma$-locally finite network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\sigma$-space ⇒ Has a $\sigma$-locally finite network -/
@[pibase topology T000147]
theorem hasSigmaLocallyFiniteNetwork_of_sigmaSpace (X : Type*) [TopologicalSpace X] [PiBase.SigmaSpace X] :
    PiBase.HasSigmaLocallyFiniteNetwork X :=
  inferInstance

end PiBase
