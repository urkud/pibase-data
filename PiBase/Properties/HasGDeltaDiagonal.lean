module

public import PiBase.Properties.Common

/-!
# Has a $G_\delta$-diagonal (P000106)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The diagonal is a $G_δ$ set in `X × X`. -/
@[pibase topology P000106]
class HasGDeltaDiagonal (X : Type*) [TopologicalSpace X] : Prop where
  isGδ_diagonal : IsGδ (diagonal X)

end PiBase
