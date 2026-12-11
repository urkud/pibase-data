module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.IndiscreteTwoPoint

/-!
# Traits of `IndiscreteTwoPoint` (S000004)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IndiscreteTwoPoint

/-- S000004 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial IndiscreteTwoPoint :=
  inferInstance

/-- S000004 has P000129. -/
@[pibase_trait]
theorem indiscreteTopology : IndiscreteTopology IndiscreteTwoPoint :=
  inferInstance

end PiBase.IndiscreteTwoPoint
