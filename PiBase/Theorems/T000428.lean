module

public import Mathlib
public import PiBase.Properties.CardinalityGeThree

/-!
# T000428: Cardinality $\geq 3$ ⇒ Has multiple points
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cardinality $\geq 3$ ⇒ Has multiple points -/
@[pibase topology T000428]
theorem nontrivial_of_cardinalityGeThree (X : Type*) [TopologicalSpace X] [CardinalityGeThree X] :
    Nontrivial X := by
  have := (CardinalityGeThree.le (X := X))
  exact Cardinal.one_lt_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) this)

end PiBase
