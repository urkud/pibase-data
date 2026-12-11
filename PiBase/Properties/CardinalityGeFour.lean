module

public import PiBase.Properties.Common

/-!
# Cardinality $\geq 4$ (P000176)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The space has at least four points. -/
@[pibase topology P000176]
class CardinalityGeFour (X : Type*) [TopologicalSpace X] : Prop where
  le : 4 ≤ #X

end PiBase
