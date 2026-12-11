module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.HilbertCube

/-!
# Traits of `HilbertCube` (S000032)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.HilbertCube

/-- S000032 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace HilbertCube :=
  inferInstance

/-- S000032 has P000026. -/
@[pibase_trait]
theorem separableSpace : TopologicalSpace.SeparableSpace HilbertCube :=
  inferInstance

/-- S000032 has P000053. -/
@[pibase_trait]
theorem metrizableSpace : TopologicalSpace.MetrizableSpace HilbertCube :=
  inferInstance

end PiBase.HilbertCube
