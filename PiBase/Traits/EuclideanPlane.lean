module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.EuclideanPlane

/-!
# Traits of `EuclideanPlane` (S000176)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.EuclideanPlane

/-- S000176 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology EuclideanPlane :=
  inferInstance

/-- S000176 has P000053. -/
@[pibase_trait]
theorem metrizableSpace : TopologicalSpace.MetrizableSpace EuclideanPlane :=
  inferInstance

end PiBase.EuclideanPlane
