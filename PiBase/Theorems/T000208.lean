module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000208: Indiscrete ∧ Has multiple points ⇒ ¬Has an isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ∧ Has multiple points ⇒ ¬Has an isolated point -/
@[pibase topology T000208]
theorem not_hasIsolatedPoint_of_indiscreteTopology_of_nontrivial (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] [Nontrivial X] :
    ¬HasIsolatedPoint X := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_ne x
  rcases (IndiscreteTopology.isOpen_iff _).1 hx with h | h
  · simp at h
  · exact hy (h ▸ mem_univ y : y ∈ ({x} : Set X))


end PiBase
