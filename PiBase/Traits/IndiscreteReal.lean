module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.IndiscreteReal

/-!
# Traits of `IndiscreteReal` (S000194)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IndiscreteReal

/-- S000194 has P000129. -/
@[pibase_trait]
theorem indiscreteTopology : IndiscreteTopology IndiscreteReal :=
  inferInstance

end PiBase.IndiscreteReal
