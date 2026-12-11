module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.RightClosedRayRatUnit

/-!
# Traits of `RightClosedRayRatUnit` (S000150)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RightClosedRayRatUnit

/-- S000150 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete RightClosedRayRatUnit :=
  inferInstance

end PiBase.RightClosedRayRatUnit
