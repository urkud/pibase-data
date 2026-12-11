module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.Sierpinski

/-!
# Traits of `Sierpinski` (S000010)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Sierpinski

/-- S000010 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial Sierpinski :=
  inferInstance

end PiBase.Sierpinski
