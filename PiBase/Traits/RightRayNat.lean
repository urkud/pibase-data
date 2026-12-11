module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.RightRayNat

/-!
# Traits of `RightRayNat` (S000200)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RightRayNat

/-- S000200 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete RightRayNat :=
  inferInstance

end PiBase.RightRayNat
