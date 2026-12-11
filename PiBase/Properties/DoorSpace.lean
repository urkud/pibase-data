module

public import PiBase.Properties.Common

/-!
# Door (P000126)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every set is open or closed. -/
@[pibase topology P000126]
class DoorSpace (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_or_isClosed : ∀ s : Set X, IsOpen s ∨ IsClosed s

end PiBase
