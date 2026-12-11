module

public import PiBase.Properties.Common

/-!
# LOTS (P000133)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is the order topology of some linear order (a LOTS). -/
@[pibase topology P000133]
class OrderableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_order : ∃ _ : LinearOrder X, OrderTopology X

end PiBase
