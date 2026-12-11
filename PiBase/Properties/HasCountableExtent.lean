module

public import PiBase.Properties.Common

/-!
# Has countable extent (P000198)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every closed discrete subspace is countable. -/
@[pibase topology P000198]
class HasCountableExtent (X : Type*) [TopologicalSpace X] : Prop where
  countable : ∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable

end PiBase
