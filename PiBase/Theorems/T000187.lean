module

public import Mathlib

/-!
# T000187: Finite ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Countable -/
@[pibase topology T000187]
theorem countable_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    Countable X :=
  inferInstance

end PiBase
