module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.Pseudocircle

/-!
# Traits of `Pseudocircle` (S000213)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.Pseudocircle

/-- S000213 has P000078. -/
@[pibase_trait]
theorem finite : Finite Pseudocircle :=
  inferInstance

end PiBase.Pseudocircle
