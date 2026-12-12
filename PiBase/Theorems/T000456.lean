module

public import Mathlib
public import PiBase.Properties.CountablyInfinite

/-!
# T000456: Countable ∧ ¬Finite ⇒ Countably infinite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ ¬Finite ⇒ Countably infinite -/
@[pibase topology T000456]
theorem countablyInfinite_of_countable_of_not_finite (X : Type*) [TopologicalSpace X]
    [Countable X] (h : ¬Finite X) :
    CountablyInfinite X := by
  have : Infinite X := not_finite_iff_infinite.1 h
  exact {}

end PiBase
