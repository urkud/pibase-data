module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.CountableBouquetCircles

/-!
# Traits of `CountableBouquetCircles` (S000139)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CountableBouquetCircles

/-- S000139 has P000042. -/
@[pibase_trait]
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace CountableBouquetCircles :=
  inferInstance

end PiBase.CountableBouquetCircles
