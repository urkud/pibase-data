module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.IndiscreteNat

/-!
# Traits of `IndiscreteNat` (S000193)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IndiscreteNat

/-- S000193 has P000129. -/
@[pibase_trait]
theorem indiscreteTopology : IndiscreteTopology IndiscreteNat :=
  inferInstance

end PiBase.IndiscreteNat
