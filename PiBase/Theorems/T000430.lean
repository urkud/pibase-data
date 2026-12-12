module

public import Mathlib
public import PiBase.Properties.CardinalityGeFour
public import PiBase.Properties.CardinalityGeThree

/-!
# T000430: Cardinality $\geq 4$ ⇒ Cardinality $\geq 3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\geq 4$ ⇒ Cardinality $\geq 3$ -/
@[pibase topology T000430]
theorem cardinalityGeThree_of_cardinalityGeFour (X : Type*) [TopologicalSpace X]
    [CardinalityGeFour X] :
    CardinalityGeThree X := by
  exact ⟨le_trans (by norm_num) (CardinalityGeFour.le (X := X))⟩

end PiBase
