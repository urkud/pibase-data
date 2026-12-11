module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.HellySpace

/-!
# Traits of `HellySpace` (S000105)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.HellySpace

/-- S000105 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space HellySpace :=
  inferInstance

end PiBase.HellySpace
