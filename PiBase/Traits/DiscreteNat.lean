module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties
public import PiBase.Spaces.DiscreteNat

/-!
# Traits of `DiscreteNat` (S000002)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DiscreteNat

/-- S000002 has P000052. -/
@[pibase_trait]
theorem discreteTopology : DiscreteTopology DiscreteNat :=
  inferInstance

/-- S000002 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite DiscreteNat := ⟨⟩

end PiBase.DiscreteNat
