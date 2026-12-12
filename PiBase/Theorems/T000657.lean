module

public import Mathlib

/-!
# T000657: Noetherian ⇒ Hereditarily Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ⇒ Hereditarily Lindelöf -/
@[pibase topology T000657]
theorem hereditarilyLindelofSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    HereditarilyLindelofSpace X := by
  exact ⟨fun s _ ↦ (NoetherianSpace.isCompact s).isLindelof⟩

end PiBase
