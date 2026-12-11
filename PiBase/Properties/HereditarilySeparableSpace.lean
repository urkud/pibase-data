module

public import PiBase.Properties.Common

/-!
# Hereditarily separable (P000180)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every subspace is separable. -/
@[pibase topology P000180]
class HereditarilySeparableSpace (X : Type*) [TopologicalSpace X] : Prop where
  separableSpace : ∀ S : Set X, SeparableSpace S

end PiBase
