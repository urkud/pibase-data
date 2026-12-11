module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.OnePointSequentialFan

/-!
# Traits of `OnePointSequentialFan` (S000097)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OnePointSequentialFan

/-- S000097 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace OnePointSequentialFan :=
  inferInstance

end PiBase.OnePointSequentialFan
