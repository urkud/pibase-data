module

public import PiBase.Properties.Common

/-!
# Countable sets are discrete (P000168)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every countable subspace is discrete. -/
@[pibase topology P000168]
class CountableSetsDiscrete (X : Type*) [TopologicalSpace X] : Prop where
  discreteTopology : ∀ S : Set X, S.Countable → DiscreteTopology S

end PiBase
