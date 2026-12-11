module

public import PiBase.Properties.Common

/-!
# Has a closed point (P000107)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Some singleton is closed. -/
@[pibase topology P000107]
class HasClosedPoint (X : Type*) [TopologicalSpace X] : Prop where
  exists_isClosed : ∃ x : X, IsClosed {x}

end PiBase
