module

public import Mathlib
public import PiBase.Properties.WeaklyLindelofSpace

/-!
# T000128: Lindelöf ⇒ Weakly Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ⇒ Weakly Lindelöf -/
@[pibase topology T000128]
theorem weaklyLindelofSpace_of_lindelofSpace (X : Type*) [TopologicalSpace X] [LindelofSpace X] :
    WeaklyLindelofSpace X := by
  refine ⟨fun 𝒰 ⟨ho, hc⟩ ↦ ?_⟩
  obtain ⟨r, hsub, hr, hcov⟩ := isLindelof_univ.elim_countable_subcover_image
    (b := 𝒰) (c := id) ho (by simp [← sUnion_eq_biUnion, hc])
  have : ⋃₀ r = Set.univ := by simpa [sUnion_eq_biUnion, univ_subset_iff] using hcov
  exact ⟨r, hsub, hr, this ▸ dense_univ⟩

end PiBase
