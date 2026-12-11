module

public import PiBase.Properties.Common

/-!
# Cardinality $\geq 3$ (P000175)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The space has at least three points. -/
@[pibase topology P000175]
class CardinalityGeThree (X : Type*) [TopologicalSpace X] : Prop where
  le : 3 ≤ #X

end PiBase
