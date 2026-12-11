module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.UnitInterval

/-!
# Traits of `UnitInterval` (S000158)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.UnitInterval

/-- S000158 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace UnitInterval :=
  inferInstance

/-- S000158 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial UnitInterval :=
  inferInstance

end PiBase.UnitInterval
