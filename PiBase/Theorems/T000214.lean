module

public import Mathlib
public import PiBase.Properties.FullyNormalSpace
public import PiBase.Properties.StronglyCollectionwiseNormalSpace

/-!
# T000214: Fully normal ⇒ Strongly collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fully normal ⇒ Strongly collectionwise normal -/
@[pibase topology T000214]
theorem stronglyCollectionwiseNormalSpace_of_fullyNormalSpace (X : Type*) [TopologicalSpace X]
    [FullyNormalSpace X] :
    StronglyCollectionwiseNormalSpace X := by
  refine ⟨fun U hU ↦ ?_⟩
  have hx : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ×ˢ W ⊆ U := by
    intro x
    have : U ∈ 𝓝 (x, x) := mem_nhdsSet_iff_forall.1 hU _ (mem_diagonal x)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 this
    exact ⟨interior (u ∩ v), isOpen_interior,
      mem_interior_iff_mem_nhds.2 (inter_mem hu hv),
      (Set.prod_mono (interior_subset.trans inter_subset_left)
        (interior_subset.trans inter_subset_right)).trans huv⟩
  choose W hWo hxW hWU using hx
  obtain ⟨𝒱, ⟨h𝒱o, h𝒱c⟩, h𝒱⟩ := FullyNormalSpace.exists_starRefinement (range W)
    ⟨by rintro _ ⟨x, rfl⟩; exact hWo x, eq_univ_of_forall fun x ↦ ⟨W x, ⟨x, rfl⟩, hxW x⟩⟩
  refine ⟨⋃ G ∈ 𝒱, G ×ˢ G, (isOpen_biUnion fun G hG ↦ (h𝒱o G hG).prod (h𝒱o G hG)).mem_nhdsSet.2
    ?_, ?_⟩
  · rintro ⟨x, y⟩ (rfl : x = y)
    obtain ⟨G, hG, hxG⟩ := mem_sUnion.1 (h𝒱c.symm ▸ mem_univ x : x ∈ ⋃₀ 𝒱)
    exact mem_biUnion hG ⟨hxG, hxG⟩
  · rintro ⟨a, b⟩ ⟨z, h1, h2⟩
    simp only [mem_iUnion, mem_prod] at h1 h2
    obtain ⟨G1, hG1, ha, hz1⟩ := h1
    obtain ⟨G2, hG2, hz2, hb⟩ := h2
    obtain ⟨_, ⟨x, rfl⟩, hst⟩ := h𝒱 G1 hG1
    refine hWU x ⟨hst ⟨G1, ⟨hG1, a, ha, ha⟩, ha⟩, hst ⟨G2, ⟨hG2, z, hz2, hz1⟩, hb⟩⟩


end PiBase
