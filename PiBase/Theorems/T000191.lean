module

public import Mathlib
public import PiBase.Properties.CardinalityEqAlephOne

/-!
# T000191: Cardinality $=\aleph_1$ ⇒ ¬Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Cardinality $=\aleph_1$ ⇒ ¬Countable -/
@[pibase topology T000191]
theorem not_countable_of_cardinalityEqAlephOne (X : Type*) [TopologicalSpace X]
    [CardinalityEqAlephOne X] :
    ¬Countable X := by
  intro h
  have h1 : ℵ_ 1 ≤ ℵ₀ := CardinalityEqAlephOne.eq (X := X) ▸ mk_le_aleph0
  exact (aleph0_lt_aleph_one.trans_le h1).false

end PiBase
