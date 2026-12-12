module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000292: Anticompact ∧ $k_1$-space ⇒ Locally finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $k_1$-space ⇒ Locally finite -/
@[pibase topology T000292]
theorem locallyFiniteSpace_of_anticompactSpace_of_compactlyCoherentSpace (X : Type*)
    [TopologicalSpace X] [AnticompactSpace X] [CompactlyCoherentSpace X] :
    LocallyFiniteSpace X := by
  refine ⟨fun x => ?_⟩
  set S := {U : Set X | IsOpen U ∧ x ∈ U}
  have hxN : x ∈ ⋂₀ S := fun U hU => hU.2
  have hNo : IsOpen (⋂₀ S) := by
    refine CompactlyCoherentSpace.isCoherentWith.isOpen_of_forall_induced _ fun K hK => ?_
    have : Finite K := (AnticompactSpace.finite_of_isCompact K hK).to_subtype
    rw [preimage_sInter, ← sInter_image]
    refine Set.Finite.isOpen_sInter (toFinite _) ?_
    rintro _ ⟨U, hU, rfl⟩
    exact hU.1.preimage continuous_subtypeVal
  have hNc : IsCompact (⋂₀ S) := by
    refine isCompact_of_finite_subcover fun U hUo hcov => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hxN)
    exact ⟨{i}, by simpa using sInter_subset_of_mem (show U i ∈ S from ⟨hUo i, hi⟩)⟩
  exact ⟨_, hNo.mem_nhds hxN, AnticompactSpace.finite_of_isCompact _ hNc⟩

end PiBase
