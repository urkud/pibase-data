module

public import Mathlib
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.CardinalityLeTwoPowContinuum

/-!
# T000390: Cardinality $\leq\mathfrak c$ ⇒ Cardinality $\leq 2^{\mathfrak c}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\leq\mathfrak c$ ⇒ Cardinality $\leq 2^{\mathfrak c}$ -/
@[pibase topology T000390]
theorem cardinalityLeTwoPowContinuum_of_cardinalityLeContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityLeContinuum X] :
    CardinalityLeTwoPowContinuum X :=
  ⟨CardinalityLeContinuum.le.trans (Cardinal.cantor _).le⟩

end PiBase
