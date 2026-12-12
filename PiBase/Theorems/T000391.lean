module

public import Mathlib
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.CardinalityLtContinuum

/-!
# T000391: Cardinality $\leq\mathfrak c$ ∧ ¬Cardinality $\lt\mathfrak c$ ⇒ Cardinality $=\mathfrak
  c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\leq\mathfrak c$ ∧ ¬Cardinality $\lt\mathfrak c$ ⇒ Cardinality $=\mathfrak c$ -/
@[pibase topology T000391]
theorem cardinalityEqContinuum_of_cardinalityLeContinuum_of_not_cardinalityLtContinuum (X : Type*)
    [TopologicalSpace X] [CardinalityLeContinuum X] (h : ¬CardinalityLtContinuum X) :
    CardinalityEqContinuum X :=
  ⟨CardinalityLeContinuum.le.eq_of_not_lt fun h' ↦ h ⟨h'⟩⟩

end PiBase
