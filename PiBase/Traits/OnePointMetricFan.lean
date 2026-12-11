module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.OnePointMetricFan

/-!
# Traits of `OnePointMetricFan` (S000185)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OnePointMetricFan

/-- S000185 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace OnePointMetricFan :=
  inferInstance

end PiBase.OnePointMetricFan
