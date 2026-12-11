module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.Circle

/-!
# Traits of `Circle` (S000170)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Circle

/-- S000170 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space Circle :=
  inferInstance

end PiBase.Circle
