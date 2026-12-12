module

public import Mathlib

/-!
# T000248: ¬Has multiple points ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- ¬Has multiple points ⇒ Discrete -/
@[pibase topology T000248]
theorem discreteTopology_of_not_nontrivial (X : Type*) [TopologicalSpace X] (h : ¬Nontrivial X) :
    DiscreteTopology X := by
  have : Subsingleton X := not_nontrivial_iff_subsingleton.1 h
  infer_instance

end PiBase
