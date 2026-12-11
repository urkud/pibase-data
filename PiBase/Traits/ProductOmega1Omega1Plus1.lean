module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.ProductOmega1Omega1Plus1

/-!
# Traits of `ProductOmega1Omega1Plus1` (S000218)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.ProductOmega1Omega1Plus1

/-- S000218 has P000006. -/
@[pibase_trait]
theorem t35Space : T35Space ProductOmega1Omega1Plus1 :=
  inferInstance

end PiBase.ProductOmega1Omega1Plus1
