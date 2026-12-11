module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.DiscreteThree

/-!
# Traits of `DiscreteThree` (S000189)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DiscreteThree

/-- S000189 has P000052. -/
@[pibase_trait]
theorem discreteTopology : DiscreteTopology DiscreteThree :=
  inferInstance

end PiBase.DiscreteThree
