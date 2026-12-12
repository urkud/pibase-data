module

public import Mathlib
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.RealcompactSpace

/-!
# T000386: Pseudocompact ∧ Realcompact ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudocompact ∧ Realcompact ⇒ Compact -/
@[pibase topology T000386]
theorem compactSpace_of_pseudocompactSpace_of_realcompactSpace (X : Type*) [TopologicalSpace X]
    [PseudocompactSpace X] [RealcompactSpace X] :
    CompactSpace X := by
  obtain ⟨Γ, f, hf⟩ := RealcompactSpace.exists_closedEmbedding (X := X)
  have hb : ∀ i, ∃ C, ∀ x, |f x i| ≤ C := fun i ↦
    PseudocompactSpace.bounded ⟨fun x ↦ f x i, (continuous_apply i).comp hf.continuous⟩
  choose C hC using hb
  have hK : IsCompact (Set.pi univ fun i ↦ Icc (-C i) (C i)) := isCompact_univ_pi fun _ ↦
    isCompact_Icc
  have hr : IsCompact (f '' univ) := by
    refine hK.of_isClosed_subset (image_univ ▸ hf.isClosed_range) ?_
    rintro _ ⟨x, -, rfl⟩ i -
    exact abs_le.1 (hC i x)
  exact ⟨hf.isEmbedding.isCompact_iff.2 hr⟩

end PiBase
