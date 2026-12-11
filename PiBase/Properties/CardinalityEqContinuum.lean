module

public import PiBase.Properties.Common

/-!
# Cardinality $=\mathfrak c$ (P000065)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- The cardinality of the space is `𝔠`. -/
@[pibase topology P000065]
class CardinalityEqContinuum (X : Type*) [TopologicalSpace X] : Prop where
  eq : #X = 𝔠

end PiBase
