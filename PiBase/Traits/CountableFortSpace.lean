module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.CountableFortSpace

/-!
# Traits of `CountableFortSpace` (S000020)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CountableFortSpace

/-- S000020 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace CountableFortSpace :=
  inferInstance

end PiBase.CountableFortSpace
