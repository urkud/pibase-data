module

public import Mathlib
public import PiBase.Properties.PresimplyConnectedSpace

/-!
# T000583: Contractible ⇒ Simply connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Contractible ⇒ Simply connected -/
@[pibase topology T000583]
theorem presimplyConnectedSpace_of_contractibleSpace (X : Type*) [TopologicalSpace X]
    [ContractibleSpace X] :
    PresimplyConnectedSpace X := by
  exact ⟨Or.inr inferInstance⟩

end PiBase
