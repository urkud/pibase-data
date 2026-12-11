module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.ContinuumPowerDiscreteNat

/-!
# Traits of `ContinuumPowerDiscreteNat` (S000101)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.ContinuumPowerDiscreteNat

/-- S000101 has P000006. -/
@[pibase_trait]
theorem t35Space : T35Space ContinuumPowerDiscreteNat :=
  inferInstance

end PiBase.ContinuumPowerDiscreteNat
