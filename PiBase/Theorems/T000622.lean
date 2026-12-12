module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.ShrinkingSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000622: Ultraconnected ∧ Shrinking ∧ ¬Empty ⇒ Has a point with a unique neighborhood
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ∧ Shrinking ∧ ¬Empty ⇒ Has a point with a unique neighborhood -/
@[pibase topology T000622]
theorem hasPointWithUniqueNeighborhood_of_ultraconnectedSpace_of_shrinkingSpace_of_not_isEmpty
    (X : Type*) [TopologicalSpace X] [UltraconnectedSpace X] [ShrinkingSpace X] (h : ¬IsEmpty X) :
    HasPointWithUniqueNeighborhood X := by
  obtain ⟨x0⟩ := not_isEmpty_iff.mp h
  by_contra hne
  have hfocal : ∀ y : X, ∃ x : X, y ∉ closure {x} := by
    intro y
    by_contra hy
    push Not at hy
    apply hne
    refine ⟨y, top_unique fun s hs => ?_⟩
    have hint : interior s = univ := by
      by_contra hne'
      obtain ⟨z, hz⟩ := nonempty_compl.2 hne'
      have hc : IsClosed (interior s)ᶜ := isOpen_interior.isClosed_compl
      exact (closure_minimal (singleton_subset_iff.2 hz) hc (hy z))
        (mem_interior_iff_mem_nhds.2 hs)
    have : s = univ := eq_univ_of_univ_subset (hint ▸ interior_subset)
    simp [this]
  obtain ⟨V, hV, hcov⟩ := ShrinkingSpace.exists_shrinking X (fun x : X => (closure {x})ᶜ)
    (fun x => isClosed_closure.isOpen_compl) (by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨x, hx⟩ := hfocal y
      exact mem_iUnion.2 ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hcov ▸ mem_univ x0)
  obtain ⟨z, hz1, hz2⟩ := UltraconnectedSpace.inter_nonempty _ _ (isClosed_closure (s := V x))
    (isClosed_closure (s := {x})) ⟨x0, subset_closure hx⟩ ⟨x, subset_closure rfl⟩
  exact (hV x).2 hz1 hz2

end PiBase
