module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.EmptySpace

/-!
# Traits of `EmptySpace` (S000163)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.EmptySpace

/-- S000163 has P000137. -/
@[pibase_trait]
theorem isEmpty : IsEmpty EmptySpace :=
  inferInstance

end PiBase.EmptySpace
