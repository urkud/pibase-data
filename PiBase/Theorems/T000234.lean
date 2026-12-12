module

public import Mathlib
public import PiBase.Properties.KCSpace
public import PiBase.Properties.StronglyKCSpace

/-!
# T000234: Strongly KC ⇒ KC
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly KC ⇒ KC -/
@[pibase topology T000234]
theorem kcSpace_of_stronglyKCSpace (X : Type*) [TopologicalSpace X] [StronglyKCSpace X] :
    KCSpace X := by
  exact ⟨fun K hK ↦ StronglyKCSpace.isClosed_of_isCountablyCompact K hK.isCountablyCompact⟩

end PiBase
