module

public import Mathlib
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000632: Ultraconnected ∧ Has a closed point ⇒ Has a point with a unique neighborhood
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ∧ Has a closed point ⇒ Has a point with a unique neighborhood -/
@[pibase topology T000632]
theorem hasPointWithUniqueNeighborhood_of_ultraconnectedSpace_of_hasClosedPoint (X : Type*)
    [TopologicalSpace X] [UltraconnectedSpace X] [HasClosedPoint X] :
    HasPointWithUniqueNeighborhood X := by
  obtain ⟨p, hp⟩ := HasClosedPoint.exists_isClosed (X := X)
  refine ⟨p, ?_⟩
  refine top_unique fun s hs => ?_
  have hint : interior s = univ := by
    by_contra hne
    have hc : IsClosed (interior s)ᶜ := isOpen_interior.isClosed_compl
    obtain ⟨y, hy⟩ := nonempty_compl.2 hne
    obtain ⟨z, hz1, hz2⟩ := UltraconnectedSpace.inter_nonempty _ _ hc hp ⟨y, hy⟩ ⟨p, rfl⟩
    rw [mem_singleton_iff] at hz2
    subst hz2
    exact hz1 (mem_interior_iff_mem_nhds.2 hs)
  have : s = univ := eq_univ_of_univ_subset (hint ▸ interior_subset)
  simp [this]

end PiBase
