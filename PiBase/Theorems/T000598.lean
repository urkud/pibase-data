module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000598: Has a point with a unique neighborhood ⇒ Ultraconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ⇒ Ultraconnected -/
@[pibase topology T000598]
theorem ultraconnectedSpace_of_hasPointWithUniqueNeighborhood (X : Type*) [TopologicalSpace X]
    [HasPointWithUniqueNeighborhood X] :
    UltraconnectedSpace X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  refine ⟨fun A B hA hB hAn hBn => ?_⟩
  have key : ∀ C : Set X, IsClosed C → C.Nonempty → p ∈ C := by
    intro C hC ⟨c, hc⟩
    by_contra hpC
    have h1 : Cᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hpC
    rw [hp] at h1
    have : Cᶜ = univ := by simpa using h1
    exact (eq_univ_iff_forall.1 this c) hc
  exact ⟨p, key A hA hAn, key B hB hBn⟩

end PiBase
