module

public import Mathlib
public import PiBase.Properties.PSpace

/-!
# T000350: Alexandrov ⇒ P-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ⇒ P-space -/
@[pibase topology T000350]
theorem pSpace_of_alexandrovDiscrete (X : Type*) [TopologicalSpace X] [AlexandrovDiscrete X] :
    PSpace X := by
  exact ⟨fun U hU ↦ isOpen_iInter hU⟩

end PiBase
