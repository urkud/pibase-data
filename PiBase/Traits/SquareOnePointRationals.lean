module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.SquareOnePointRationals

/-!
# Traits of `SquareOnePointRationals` (S000031)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.SquareOnePointRationals

/-- S000031 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace SquareOnePointRationals :=
  inferInstance

end PiBase.SquareOnePointRationals
