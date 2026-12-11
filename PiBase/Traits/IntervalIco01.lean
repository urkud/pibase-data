module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.IntervalIco01

/-!
# Traits of `IntervalIco01` (S000210)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IntervalIco01

/-- S000210 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial IntervalIco01 :=
  inferInstance

end PiBase.IntervalIco01
