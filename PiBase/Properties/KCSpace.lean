module

public import PiBase.Properties.Common

/-!
# KC (P000100)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every compact set is closed. -/
@[pibase topology P000100]
class KCSpace (X : Type*) [TopologicalSpace X] : Prop where
  isClosed_of_isCompact : ∀ K : Set X, IsCompact K → IsClosed K

end PiBase
