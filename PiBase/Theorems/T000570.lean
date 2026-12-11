module

public import Mathlib
public import PiBase.Properties.ProximalSpace

/-!
# T000570: Proximal ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Proximal ⇒ Completely regular -/
@[pibase topology T000570]
theorem completelyRegularSpace_of_proximalSpace (X : Type*) [TopologicalSpace X] [PiBase.ProximalSpace X] :
    CompletelyRegularSpace X :=
  inferInstance

end PiBase
