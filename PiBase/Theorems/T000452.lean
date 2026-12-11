module

public import Mathlib
public import PiBase.Properties.HasCutPoint

/-!
# T000452: Has a cut point ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cut point ⇒ Connected -/
@[pibase topology T000452]
theorem preconnectedSpace_of_hasCutPoint (X : Type*) [TopologicalSpace X] [PiBase.HasCutPoint X] :
    PreconnectedSpace X :=
  inferInstance

end PiBase
