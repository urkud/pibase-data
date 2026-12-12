module

public import Mathlib
public import PiBase.Properties.CardinalityGeFour

/-!
# T000431: ¬Finite ⇒ Cardinality $\geq 4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- ¬Finite ⇒ Cardinality $\geq 4$ -/
@[pibase topology T000431]
theorem cardinalityGeFour_of_not_finite (X : Type*) [TopologicalSpace X] (h : ¬Finite X) :
    CardinalityGeFour X := by
  have : Infinite X := not_finite_iff_infinite.1 h
  exact ⟨(Cardinal.natCast_lt_aleph0 (n := 4)).le.trans (Cardinal.infinite_iff.1 this)⟩

end PiBase
