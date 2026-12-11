module

public import Mathlib
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.CardinalityLtContinuum

/-!
# T000068: Cardinality $\lt\mathfrak c$ ⇒ Cardinality $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\lt\mathfrak c$ ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000068]
theorem cardinalityLeContinuum_of_cardinalityLtContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityLtContinuum X] :
    CardinalityLeContinuum X :=
  ⟨CardinalityLtContinuum.lt.le⟩

end PiBase
