module

public import PiBase.Properties.Common

/-!
# Cardinality $\lt\mathfrak c$ (P000058)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The cardinality of the space is less than `𝔠`. -/
@[pibase topology P000058]
class CardinalityLtContinuum (X : Type*) [TopologicalSpace X] : Prop where
  lt : #X < 𝔠

end PiBase
