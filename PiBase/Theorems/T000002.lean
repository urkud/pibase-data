module

public import Mathlib
public import PiBase.Properties.WeaklyCountablyCompactSpace

/-!
# T000002: Countably compact ⇒ Weakly countably compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably compact ⇒ Weakly countably compact -/
@[pibase topology T000002]
theorem weaklyCountablyCompactSpace_of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [CountablyCompactSpace X] :
    WeaklyCountablyCompactSpace X := by
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨a, -, ha⟩ :=
    (isCountablyCompact_univ_iff.2 ‹_›).exists_accPt_of_infinite (subset_univ A) hA
  exact ⟨a, ha⟩

end PiBase
