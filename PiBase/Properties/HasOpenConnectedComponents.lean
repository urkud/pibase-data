module

public import PiBase.Properties.Common

/-!
# Has open connected components (P000234)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every connected component is open. -/
@[pibase topology P000234]
class HasOpenConnectedComponents (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_connectedComponent : ∀ x : X, IsOpen (connectedComponent x)

end PiBase
