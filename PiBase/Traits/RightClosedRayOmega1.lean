module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.RightClosedRayOmega1

/-!
# Traits of `RightClosedRayOmega1` (S000220)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RightClosedRayOmega1

/-- S000220 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete RightClosedRayOmega1 :=
  inferInstance

end PiBase.RightClosedRayOmega1
