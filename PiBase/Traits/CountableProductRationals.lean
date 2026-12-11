module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.CountableProductRationals

/-!
# Traits of `CountableProductRationals` (S000146)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CountableProductRationals

/-- S000146 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology CountableProductRationals :=
  inferInstance

/-- S000146 has P000053. -/
@[pibase_trait]
theorem metrizableSpace : TopologicalSpace.MetrizableSpace CountableProductRationals :=
  inferInstance

end PiBase.CountableProductRationals
