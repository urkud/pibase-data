module

public import Mathlib
public import PiBase.Properties.HasCountableExtent

/-!
# T000559: Has countable extent ∧ Discrete ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable extent ∧ Discrete ⇒ Countable -/
@[pibase topology T000559]
theorem countable_of_hasCountableExtent_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [HasCountableExtent X] [DiscreteTopology X] :
    Countable X := by
  have h := HasCountableExtent.countable (X := X) univ isClosed_univ inferInstance
  exact countable_univ_iff.1 h

end PiBase
