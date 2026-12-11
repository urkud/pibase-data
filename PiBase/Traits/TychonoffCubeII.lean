module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.TychonoffCubeII

/-!
# Traits of `TychonoffCubeII` (S000103)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.TychonoffCubeII

/-- S000103 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space TychonoffCubeII :=
  inferInstance

/-- S000103 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace TychonoffCubeII :=
  inferInstance

end PiBase.TychonoffCubeII
