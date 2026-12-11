module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.OnePointArensFort

/-!
# Traits of `OnePointArensFort` (S000165)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OnePointArensFort

/-- S000165 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace OnePointArensFort :=
  inferInstance

end PiBase.OnePointArensFort
