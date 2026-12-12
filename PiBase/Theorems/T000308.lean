module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000308: $R_0$ ∧ Has an isolated point ∧ Has multiple points ⇒ ¬Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_0$ ∧ Has an isolated point ∧ Has multiple points ⇒ ¬Connected -/
@[pibase topology T000308]
theorem not_preconnectedSpace_of_r0Space_of_hasIsolatedPoint_of_nontrivial (X : Type*)
    [TopologicalSpace X] [R0Space X] [HasIsolatedPoint X] [Nontrivial X] :
    ¬PreconnectedSpace X := by
  intro hc
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen (X := X)
  have hcl : IsClosed ({x} : Set X) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have h1 : x ⤳ y := specializes_iff_mem_closure.2 hy
    have h2 : y ⤳ x := h1.symm
    exact h2.mem_open hx rfl
  rcases isClopen_iff.1 ⟨hcl, hx⟩ with h | h
  · exact (singleton_nonempty x).ne_empty h
  · obtain ⟨y, hy⟩ := exists_ne x
    exact hy (h ▸ mem_univ y : y ∈ ({x} : Set X))


end PiBase
