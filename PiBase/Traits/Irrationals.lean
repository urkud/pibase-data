module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.Irrationals

/-!
# Traits of `Irrationals` (S000028)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Irrationals

/-- S000028 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology Irrationals :=
  inferInstance

end PiBase.Irrationals
