module

public import PiBase.Properties.Common

/-!
# Cardinality $\leq 2^{\mathfrak c}$ (P000059)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The cardinality of the space is at most `2 ^ 𝔠`. -/
@[pibase topology P000059]
class CardinalityLeTwoPowContinuum (X : Type*) [TopologicalSpace X] : Prop where
  le : #X ≤ 2 ^ 𝔠

end PiBase
