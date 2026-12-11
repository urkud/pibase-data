module

public import Mathlib
public import PiBase.Properties.SigmaRelativelyCompactSpace

/-!
# T000163: $\\sigma$-compact ⇒ $\sigma$-relatively-compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\\sigma$-compact ⇒ $\sigma$-relatively-compact -/
@[pibase topology T000163]
theorem sigmaRelativelyCompactSpace_of_sigmaCompactSpace (X : Type*) [TopologicalSpace X]
    [SigmaCompactSpace X] :
    SigmaRelativelyCompactSpace X := by
  refine ⟨⟨compactCovering X, iUnion_compactCovering X, fun n 𝒰 ⟨ho, hc⟩ ↦ ?_⟩⟩
  obtain ⟨𝒱, hsub, hfin, hcov⟩ := (isCompact_compactCovering X n).elim_finite_subcover_image
    (b := 𝒰) (c := id) ho (by simp [← sUnion_eq_biUnion, hc])
  exact ⟨𝒱, hsub, hfin, by simpa [sUnion_eq_biUnion] using hcov⟩

end PiBase
