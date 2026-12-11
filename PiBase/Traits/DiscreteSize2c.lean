module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.DiscreteSize2c

/-!
# Traits of `DiscreteSize2c` (S000219)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DiscreteSize2c

/-- S000219 has P000052. -/
@[pibase_trait]
theorem discreteTopology : DiscreteTopology DiscreteSize2c :=
  inferInstance

end PiBase.DiscreteSize2c
