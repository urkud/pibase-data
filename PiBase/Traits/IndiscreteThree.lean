module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.IndiscreteThree

/-!
# Traits of `IndiscreteThree` (S000190)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IndiscreteThree

/-- S000190 has P000129. -/
@[pibase_trait]
theorem indiscreteTopology : IndiscreteTopology IndiscreteThree :=
  inferInstance

end PiBase.IndiscreteThree
