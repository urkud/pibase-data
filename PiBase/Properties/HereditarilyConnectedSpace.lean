module

public import PiBase.Properties.Common

/-!
# Hereditarily connected (P000196)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every subspace is connected (π-Base considers the empty space connected). -/
@[pibase topology P000196]
class HereditarilyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  isPreconnected : ∀ S : Set X, IsPreconnected S

end PiBase
