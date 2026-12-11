module

public import Mathlib
public import PiBase.Properties.CardinalityEqAlephOne
public import PiBase.Properties.CardinalityLeContinuum

/-!
# T000190: Cardinality $=\aleph_1$ ⇒ Cardinality $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Cardinality $=\aleph_1$ ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000190]
theorem cardinalityLeContinuum_of_cardinalityEqAlephOne (X : Type*) [TopologicalSpace X]
    [CardinalityEqAlephOne X] :
    CardinalityLeContinuum X :=
  ⟨CardinalityEqAlephOne.eq.trans_le aleph_one_le_continuum⟩

end PiBase
