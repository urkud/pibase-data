module

public import Mathlib
public import PiBase.Properties.K3Space
public import PiBase.Properties.LocallyHausdorffSpace

/-!
# T000436: Locally Hausdorff ∧ $k_2$-space ⇒ $k_3$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally Hausdorff ∧ $k_2$-space ⇒ $k_3$-space -/
@[pibase topology T000436]
theorem k3Space_of_locallyHausdorffSpace_of_compactlyGeneratedSpace (X : Type*)
    [TopologicalSpace X] [LocallyHausdorffSpace X] [CompactlyGeneratedSpace X] :
    K3Space X := by
  refine ⟨⟨fun u hu ↦ CompactlyGeneratedSpace.isOpen' fun K _ _ _ f hf ↦ ?_⟩⟩
  refine isOpen_iff_mem_nhds.2 fun k hk ↦ ?_
  obtain ⟨U, hU, hT2⟩ := LocallyHausdorffSpace.exists_nhds (f k)
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds (hf.continuousAt.preimage_mem_nhds hU)
  have hDU : f '' C ⊆ U := image_subset_iff.2 hCU
  have hD : IsCompact (f '' C) ∧ T2Space (f '' C) :=
    ⟨hCc.image hf, (Topology.IsEmbedding.inclusion hDU).t2Space⟩
  obtain ⟨V, hV, hVu⟩ := isOpen_induced_iff.1 (hu _ hD)
  have hmem : ∀ c ∈ C, f c ∈ V ↔ f c ∈ u := fun c hc ↦ by
    have := congrArg (fun s ↦ (⟨f c, mem_image_of_mem f hc⟩ : f '' C) ∈ s) hVu
    simpa using this
  have hkV : f k ∈ V := (hmem k (mem_of_mem_nhds hC)).2 hk
  filter_upwards [hC, hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hkV)] with c hc hcV
  exact (hmem c hc).1 hcV

end PiBase
