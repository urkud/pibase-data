module

public import PiBase.Properties.Common

/-!
# Stone space (P000195)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A compact Hausdorff totally disconnected space. -/
@[pibase topology P000195]
class StoneSpace (X : Type*) [TopologicalSpace X] : Prop
    extends CompactSpace X, T2Space X, TotallyDisconnectedSpace X

end PiBase
