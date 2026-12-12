module

public import Mathlib
public import PiBase.Properties.StronglyCollectionwiseNormalSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000656: Ultraconnected ⇒ Strongly collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ⇒ Strongly collectionwise normal -/
@[pibase topology T000656]
theorem stronglyCollectionwiseNormalSpace_of_ultraconnectedSpace (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] :
    StronglyCollectionwiseNormalSpace X := by
  refine ⟨fun U hU ↦ ⟨univ, univ_mem, ?_⟩⟩
  have hU' : U = univ := by
    refine eq_univ_of_forall fun ⟨a, b⟩ ↦ ?_
    obtain ⟨z, hza, hzb⟩ := UltraconnectedSpace.inter_nonempty (closure {a}) (closure {b})
      isClosed_closure isClosed_closure ⟨a, subset_closure rfl⟩ ⟨b, subset_closure rfl⟩
    have hz : U ∈ 𝓝 (z, z) := mem_nhdsSet_iff_forall.1 hU _ (mem_diagonal z)
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1 (by simpa [nhds_prod_eq] using hz)
    have h1 : a ∈ s := by
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hza s hs
      rwa [mem_singleton_iff.1 hy'] at hy
    have h2 : b ∈ t := by
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hzb t ht
      rwa [mem_singleton_iff.1 hy'] at hy
    exact hst ⟨h1, h2⟩
  simp [hU']

end PiBase
