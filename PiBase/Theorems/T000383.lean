module

public import Mathlib
public import PiBase.Lemmas.Measurable
public import PiBase.Properties.CardinalityLeTwoPowContinuum
public import PiBase.Properties.CardinalityLtMeasurable

/-!
# T000383: Cardinality $\leq 2^{\mathfrak c}$ ⇒ Cardinality less than every measurable cardinal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\leq 2^{\mathfrak c}$ ⇒ Cardinality less than every measurable cardinal -/
@[pibase topology T000383]
theorem cardinalityLtMeasurable_of_cardinalityLeTwoPowContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityLeTwoPowContinuum X] :
    CardinalityLtMeasurable X := by
  refine ⟨fun α hα ↦ CardinalityLeTwoPowContinuum.le.trans_lt ?_⟩
  exact two_pow_lt_of_isMeasurableCardinalType hα (continuum_lt_of_isMeasurableCardinalType hα)

end PiBase
