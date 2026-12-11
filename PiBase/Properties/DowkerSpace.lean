module

public import PiBase.Properties.Common

/-!
# Dowker (P000127)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A normal Hausdorff space `X` such that `X × [0, 1]` is not normal. -/
@[pibase topology P000127]
class DowkerSpace (X : Type*) [TopologicalSpace X] : Prop extends T4Space X where
  not_normalSpace : ¬NormalSpace (X × unitInterval)

end PiBase
