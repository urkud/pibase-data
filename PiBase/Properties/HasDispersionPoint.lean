module

public import PiBase.Properties.Common

/-!
# Has a dispersion point (P000045)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A connected space with a point `p` such that `X \ {p}` is totally disconnected. -/
@[pibase topology P000045]
class HasDispersionPoint (X : Type*) [TopologicalSpace X] : Prop extends PreconnectedSpace X where
  exists_dispersionPoint : ∃ p : X, TotallyDisconnectedSpace ({p}ᶜ : Set X)

end PiBase
