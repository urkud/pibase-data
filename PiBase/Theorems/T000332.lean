module

public import Mathlib
public import PiBase.Properties.LocallyEuclideanHalfSpace

/-!
# T000332: Locally a Euclidean half-space ⇒ Locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally a Euclidean half-space ⇒ Locally compact -/
@[pibase topology T000332]
theorem locallyCompactSpace_of_locallyEuclideanHalfSpace (X : Type*) [TopologicalSpace X]
    [LocallyEuclideanHalfSpace X] :
    LocallyCompactSpace X := by
  refine ⟨fun x N hN ↦ ?_⟩
  obtain ⟨n, U, V, hU, hV, ⟨e⟩⟩ := LocallyEuclideanHalfSpace.exists_nhds x
  have hcl : IsClosed (halfSpace n) := by
    have : halfSpace n = ⋂ i : Fin n, ⋂ _ : i.val + 1 = n, {x | 0 ≤ x i} := by
      ext; simp [halfSpace]
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_apply i)
  have : LocallyCompactSpace (halfSpace n) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace V := hV.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace U := e.isClosedEmbedding.locallyCompactSpace
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hN' : (Subtype.val ⁻¹' N : Set U) ∈ 𝓝 (⟨x, hxU⟩ : U) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hN
  obtain ⟨s, hs, hsN, hsc⟩ := local_compact_nhds hN'
  refine ⟨Subtype.val '' s, ?_, by simpa [image_subset_iff] using hsN,
    hsc.image continuous_subtypeVal⟩
  rw [← nhdsWithin_eq_nhds.2 hU]
  change _ ∈ 𝓝[U] ((⟨x, hxU⟩ : U) : X)
  rw [← map_nhds_subtypeVal]
  exact image_mem_map hs

end PiBase
