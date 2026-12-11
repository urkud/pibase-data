module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.AppertSpace

/-!
# Traits of `AppertSpace` (S000096)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.AppertSpace

/-- S000096 has P000057. -/
@[pibase_trait]
theorem countable : Countable AppertSpace :=
  inferInstance

end PiBase.AppertSpace
