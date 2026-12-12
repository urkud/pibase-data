module

public import Mathlib
public import PiBase.Properties.CountablyInfinite

/-!
# T000455: Countably infinite ⇒ ¬Finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably infinite ⇒ ¬Finite -/
@[pibase topology T000455]
theorem not_finite_of_countablyInfinite (X : Type*) [TopologicalSpace X] [CountablyInfinite X] :
    ¬Finite X := by
  intro h
  exact not_finite X

end PiBase
