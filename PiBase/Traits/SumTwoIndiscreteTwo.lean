module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.SumTwoIndiscreteTwo

/-!
# Traits of `SumTwoIndiscreteTwo` (S000184)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.SumTwoIndiscreteTwo

/-- S000184 has P000078. -/
@[pibase_trait]
theorem finite : Finite SumTwoIndiscreteTwo :=
  inferInstance

end PiBase.SumTwoIndiscreteTwo
