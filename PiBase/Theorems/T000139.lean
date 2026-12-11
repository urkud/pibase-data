module

public import Mathlib
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.CardinalityLeContinuum

/-!
# T000139: Cardinality $=\mathfrak c$ ⇒ Cardinality $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $=\mathfrak c$ ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000139]
theorem cardinalityLeContinuum_of_cardinalityEqContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityEqContinuum X] :
    CardinalityLeContinuum X :=
  ⟨CardinalityEqContinuum.eq.le⟩

end PiBase
