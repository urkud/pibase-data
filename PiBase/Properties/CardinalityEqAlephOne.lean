module

public import PiBase.Properties.Common

/-!
# Cardinality $=\aleph_1$ (P000114)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The cardinality of the space is `ℵ₁`. -/
@[pibase topology P000114]
class CardinalityEqAlephOne (X : Type*) [TopologicalSpace X] : Prop where
  eq : #X = ℵ_ 1

end PiBase
