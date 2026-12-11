module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties
public import PiBase.Spaces.DiscreteReal

/-!
# Traits of `DiscreteReal` (S000003)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase.DiscreteReal

/-- S000003 has P000052. -/
@[pibase_trait]
theorem discreteTopology : DiscreteTopology DiscreteReal :=
  inferInstance

/-- S000003 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum DiscreteReal :=
  ⟨(mk_congr (WithTopology.equiv ℝ ⊥)).trans mk_real⟩

end PiBase.DiscreteReal
