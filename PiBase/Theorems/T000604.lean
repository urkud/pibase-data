module

public import Mathlib
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.DensityLeContinuum

/-!
# T000604: Cardinality $\leq\mathfrak c$ ⇒ Density $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\leq\mathfrak c$ ⇒ Density $\leq\mathfrak c$ -/
@[pibase topology T000604]
theorem densityLeContinuum_of_cardinalityLeContinuum (X : Type*) [TopologicalSpace X]
    [CardinalityLeContinuum X] :
    DensityLeContinuum X := by
  exact ⟨⟨univ, dense_univ, by simpa using CardinalityLeContinuum.le (X := X)⟩⟩

end PiBase
