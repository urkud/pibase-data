module

public import PiBase.Properties.Common

/-!
# Has open path components (P000233)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every path component is open. -/
@[pibase topology P000233]
class HasOpenPathComponents (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_pathComponent : ∀ x : X, IsOpen (pathComponent x)

end PiBase
