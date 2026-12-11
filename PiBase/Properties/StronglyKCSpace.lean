module

public import PiBase.Properties.Common

/-!
# Strongly KC (P000103)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every countably compact set is closed. -/
@[pibase topology P000103]
class StronglyKCSpace (X : Type*) [TopologicalSpace X] : Prop where
  isClosed_of_isCountablyCompact : ∀ K : Set X, IsCountablyCompact K → IsClosed K

end PiBase
