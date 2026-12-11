module

public import PiBase.Properties.Common

/-!
# Has countable spread (P000197)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every discrete subspace is countable. -/
@[pibase topology P000197]
class HasCountableSpread (X : Type*) [TopologicalSpace X] : Prop where
  countable : ∀ D : Set X, DiscreteTopology D → D.Countable

end PiBase
