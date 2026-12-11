module

public import Mathlib
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork
public import PiBase.Properties.SigmaSpace

/-!
# T000150: Has a $\sigma$-locally finite network ∧ $T_3$ ⇒ $\sigma$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $\sigma$-locally finite network ∧ $T_3$ ⇒ $\sigma$-space -/
@[pibase topology T000150]
theorem sigmaSpace_of_hasSigmaLocallyFiniteNetwork_of_t3Space (X : Type*) [TopologicalSpace X]
    [HasSigmaLocallyFiniteNetwork X] [T3Space X] :
    SigmaSpace X :=
  ⟨⟩

end PiBase
