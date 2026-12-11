module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.OrdinalOmega1TimesTychonoffCube

/-!
# Traits of `OrdinalOmega1TimesTychonoffCube` (S000104)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OrdinalOmega1TimesTychonoffCube

/-- S000104 has P000006. -/
@[pibase_trait]
theorem t35Space : T35Space OrdinalOmega1TimesTychonoffCube :=
  inferInstance

end PiBase.OrdinalOmega1TimesTychonoffCube
