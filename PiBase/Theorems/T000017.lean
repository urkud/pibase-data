module

public import Mathlib
public import PiBase.Properties.CountablyParacompactSpace

/-!
# T000017: Countably compact ⇒ Countably paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably compact ⇒ Countably paracompact -/
@[pibase topology T000017]
theorem countablyParacompactSpace_of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [CountablyCompactSpace X] :
    CountablyParacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  obtain ⟨t, ht𝒰, htf, hcov⟩ := (isCountablyCompact_univ_iff.2 ‹_›).elim_finite_subcover_image
    (U := id) hc (fun U hU ↦ h𝒰.1 U hU) (by simp [← sUnion_eq_biUnion, h𝒰.2])
  refine ⟨t, ⟨fun U hU ↦ h𝒰.1 U (ht𝒰 hU), ?_⟩, fun V hV ↦ ⟨V, ht𝒰 hV, subset_rfl⟩, ?_⟩
  · simpa [sUnion_eq_biUnion, eq_univ_iff_forall] using hcov
  · have := htf.to_subtype
    exact locallyFinite_of_finite _

end PiBase
