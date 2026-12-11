module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.EuclideanReal

/-!
# Traits of `EuclideanReal` (S000025)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.EuclideanReal

/-- S000025 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology EuclideanReal :=
  inferInstance

/-- S000025 has P000053. -/
@[pibase_trait]
theorem metrizableSpace : TopologicalSpace.MetrizableSpace EuclideanReal :=
  inferInstance

end PiBase.EuclideanReal
