module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.DiamondPoset

/-!
# Traits of `DiamondPoset` (S000144)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DiamondPoset

/-- S000144 has P000078. -/
@[pibase_trait]
theorem finite : Finite DiamondPoset :=
  inferInstance

end PiBase.DiamondPoset
