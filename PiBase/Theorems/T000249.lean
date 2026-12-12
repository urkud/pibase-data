module

public import Mathlib

/-!
# T000249: ¬Has multiple points ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- ¬Has multiple points ⇒ Indiscrete -/
@[pibase topology T000249]
theorem indiscreteTopology_of_not_nontrivial (X : Type*) [TopologicalSpace X] (h : ¬Nontrivial X) :
    IndiscreteTopology X := by
  have : Subsingleton X := not_nontrivial_iff_subsingleton.1 h
  infer_instance

end PiBase
