module

public import Mathlib
public import PiBase.Properties.PseudocompactSpace

/-!
# T000004: Countably compact ⇒ Pseudocompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably compact ⇒ Pseudocompact -/
@[pibase topology T000004]
theorem pseudocompactSpace_of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [CountablyCompactSpace X] :
    PseudocompactSpace X := by
  refine ⟨fun f ↦ ?_⟩
  have hc : IsCompact (range f) := by
    rw [← image_univ]
    exact ((isCountablyCompact_univ_iff.2 ‹_›).image f.continuous).isCompact
  obtain ⟨C, hC⟩ := hc.isBounded.subset_closedBall 0
  exact ⟨C, fun x ↦ by simpa [Real.dist_eq] using hC (mem_range_self x)⟩

end PiBase
