module

public import Mathlib
public import PiBase.Properties.MeagerSpace

/-!
# T000315: Empty ⇒ Meager
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Empty ⇒ Meager -/
@[pibase topology T000315]
theorem meagerSpace_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    MeagerSpace X := by
  exact ⟨by simpa [Set.univ_eq_empty_iff.mpr ‹_›] using IsMeagre.empty⟩

end PiBase
