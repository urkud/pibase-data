module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.BaireSpaceContinuum

/-!
# Traits of `BaireSpaceContinuum` (S000102)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.BaireSpaceContinuum

/-- S000102 has P000055. -/
@[pibase_trait]
theorem isCompletelyMetrizableSpace : TopologicalSpace.IsCompletelyMetrizableSpace BaireSpaceContinuum :=
  inferInstance

end PiBase.BaireSpaceContinuum
