module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.StoneCechIntegers

/-!
# Traits of `StoneCechIntegers` (S000108)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.StoneCechIntegers

/-- S000108 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace StoneCechIntegers :=
  inferInstance

end PiBase.StoneCechIntegers
