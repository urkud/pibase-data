module

public import PiBase.Properties.Common

/-!
# Cardinality $\leq\mathfrak c$ (P000163)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The cardinality of the space is at most `𝔠`. -/
@[pibase topology P000163]
class CardinalityLeContinuum (X : Type*) [TopologicalSpace X] : Prop where
  le : #X ≤ 𝔠

end PiBase
