module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.HasDispersionPoint

/-!
# T000092: Has a dispersion point ⇒ Biconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a dispersion point ⇒ Biconnected -/
@[pibase topology T000092]
theorem biconnectedSpace_of_hasDispersionPoint (X : Type*) [TopologicalSpace X]
    [HasDispersionPoint X] :
    BiconnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_dispersionPoint (X := X)
  have key : ∀ C : Set X, p ∉ C → IsPreconnected C → C.Subsingleton := by
    intro C hpC hC
    have hpC' : {p}ᶜ ∩ C = C := inter_eq_right.2 (subset_compl_singleton_iff.2 hpC)
    have hC' : IsPreconnected ((↑) ⁻¹' C : Set ({p}ᶜ : Set X)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        hpC']
      exact hC
    have := isTotallyDisconnected_of_totallyDisconnectedSpace _ _ (subset_univ _) hC'
    simpa [Subtype.image_preimage_coe, hpC'] using this.image ((↑) : ({p}ᶜ : Set X) → X)
  refine ⟨fun A B hAB hU hA hB hA2 hB2 ↦ ?_⟩
  by_cases hpA : p ∈ A
  · exact hB2.not_subsingleton (key B (hAB.notMem_of_mem_left hpA) hB)
  · exact hA2.not_subsingleton (key A hpA hA)


end PiBase
