module

public import Mathlib

/-!
# T000247: Discrete ∧ Indiscrete ⇒ ¬Has multiple points
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ∧ Indiscrete ⇒ ¬Has multiple points -/
@[pibase topology T000247]
theorem not_nontrivial_of_discreteTopology_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [IndiscreteTopology X] :
    ¬Nontrivial X := by
  intro h
  obtain ⟨x, y, hxy⟩ := h
  have : IsOpen ({x} : Set X) := isOpen_discrete _
  rcases (IndiscreteTopology.isOpen_iff _).1 this with h | h
  · exact (singleton_nonempty x).ne_empty h
  · exact hxy ((eq_univ_iff_forall.1 h y).symm)

end PiBase
