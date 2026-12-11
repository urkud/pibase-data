module

public import PiBase.Properties.Common

/-!
# Has an isolated point (P000139)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Some singleton is open. -/
@[pibase topology P000139]
class HasIsolatedPoint (X : Type*) [TopologicalSpace X] : Prop where
  exists_isOpen : ∃ x : X, IsOpen {x}

end PiBase
