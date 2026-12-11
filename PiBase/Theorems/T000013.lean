module

public import Mathlib
public import PiBase.Properties.StronglyParacompactSpace

/-!
# T000013: Compact ⇒ Strongly paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ⇒ Strongly paracompact -/
@[pibase topology T000013]
theorem stronglyParacompactSpace_of_compactSpace (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    StronglyParacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨t, ht𝒰, htf, hcov⟩ := isCompact_univ.elim_finite_subcover_image (b := 𝒰) (c := id)
    (fun U hU ↦ h𝒰.1 U hU) (by simp [← sUnion_eq_biUnion, h𝒰.2])
  refine ⟨t, ⟨fun U hU ↦ h𝒰.1 U (ht𝒰 hU), ?_⟩, fun V hV ↦ ⟨V, ht𝒰 hV, subset_rfl⟩, ?_⟩
  · simpa [sUnion_eq_biUnion, eq_univ_iff_forall] using hcov
  · exact fun V _ ↦ htf.subset fun W hW ↦ hW.1

end PiBase
