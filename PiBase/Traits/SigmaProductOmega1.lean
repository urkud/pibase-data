module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.SigmaProductOmega1

/-!
# Traits of `SigmaProductOmega1` (S000181)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.SigmaProductOmega1

/-- S000181 has P000006. -/
@[pibase_trait]
theorem t35Space : T35Space SigmaProductOmega1 :=
  inferInstance

end PiBase.SigmaProductOmega1
