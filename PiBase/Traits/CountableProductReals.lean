module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.CountableProductReals

/-!
# Traits of `CountableProductReals` (S000030)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CountableProductReals

/-- S000030 has P000026. -/
@[pibase_trait]
theorem separableSpace : TopologicalSpace.SeparableSpace CountableProductReals :=
  inferInstance

/-- S000030 has P000042. -/
@[pibase_trait]
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace CountableProductReals :=
  inferInstance

/-- S000030 has P000055. -/
@[pibase_trait]
theorem isCompletelyMetrizableSpace : TopologicalSpace.IsCompletelyMetrizableSpace CountableProductReals :=
  inferInstance

end PiBase.CountableProductReals
