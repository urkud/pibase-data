module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.OnePointRationals

/-!
# Traits of `OnePointRationals` (S000029)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OnePointRationals

/-- S000029 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace OnePointRationals :=
  inferInstance

end PiBase.OnePointRationals
