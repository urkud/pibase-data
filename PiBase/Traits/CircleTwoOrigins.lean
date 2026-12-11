module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.CircleTwoOrigins

/-!
# Traits of `CircleTwoOrigins` (S000209)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CircleTwoOrigins

/-- S000209 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace CircleTwoOrigins :=
  inferInstance

end PiBase.CircleTwoOrigins
