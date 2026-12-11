module

public import PiBase.Properties.Common

/-!
# Fixed point property (P000089)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every continuous self-map has a fixed point. -/
@[pibase topology P000089]
class FixedPointProperty (X : Type*) [TopologicalSpace X] : Prop where
  exists_fixed : ∀ f : C(X, X), ∃ x, f x = x

end PiBase
