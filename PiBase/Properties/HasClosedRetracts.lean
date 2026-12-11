module

public import PiBase.Properties.Common

/-!
# Has closed retracts (P000101)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every retract is closed. -/
@[pibase topology P000101]
class HasClosedRetracts (X : Type*) [TopologicalSpace X] : Prop where
  isClosed : ∀ A : Set X, (∃ r : X → A, Continuous r ∧ ∀ a : A, r a = a) → IsClosed A

end PiBase
