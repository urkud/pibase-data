module

public import Mathlib
public import PiBase.Properties.KCSpace
public import PiBase.Properties.StronglyKCSpace

/-!
# T000690: KC ∧ Hereditarily Lindelöf ⇒ Strongly KC
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- KC ∧ Hereditarily Lindelöf ⇒ Strongly KC -/
@[pibase topology T000690]
theorem stronglyKCSpace_of_kcSpace_of_hereditarilyLindelofSpace (X : Type*) [TopologicalSpace X]
    [KCSpace X] [HereditarilyLindelofSpace X] :
    StronglyKCSpace X := by
  exact ⟨fun K hK ↦ KCSpace.isClosed_of_isCompact K hK.isCompact⟩

end PiBase
