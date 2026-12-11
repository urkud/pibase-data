module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.CantorSpace

/-!
# Traits of `CantorSpace` (S000026)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CantorSpace

/-- S000026 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace CantorSpace :=
  inferInstance

/-- S000026 has P000055. -/
@[pibase_trait]
theorem isCompletelyMetrizableSpace : TopologicalSpace.IsCompletelyMetrizableSpace CantorSpace :=
  inferInstance

end PiBase.CantorSpace
