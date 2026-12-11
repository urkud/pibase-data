module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.DeletedTychonoffPlank

/-!
# Traits of `DeletedTychonoffPlank` (S000079)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedTychonoffPlank

/-- S000079 has P000006. -/
@[pibase_trait]
theorem t35Space : T35Space DeletedTychonoffPlank :=
  inferInstance

end PiBase.DeletedTychonoffPlank
