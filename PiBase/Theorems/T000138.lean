module

public import Mathlib
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.CardinalityLtContinuum

/-!
# T000138: Cardinality $=\mathfrak c$ ⇒ ¬Cardinality $\lt\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $=\mathfrak c$ ⇒ ¬Cardinality $\lt\mathfrak c$ -/
@[pibase topology T000138]
theorem not_cardinalityLtContinuum_of_cardinalityEqContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityEqContinuum X] :
    ¬CardinalityLtContinuum X :=
  fun h ↦ h.lt.ne CardinalityEqContinuum.eq

end PiBase
