module

public import Mathlib

/-!
# T000250: ¬Finite ⇒ Has multiple points
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- ¬Finite ⇒ Has multiple points -/
@[pibase topology T000250]
theorem nontrivial_of_not_finite (X : Type*) [TopologicalSpace X] (h : ¬Finite X) :
    Nontrivial X := by
  by_contra h'
  have : Subsingleton X := not_nontrivial_iff_subsingleton.1 h'
  exact h inferInstance

end PiBase
