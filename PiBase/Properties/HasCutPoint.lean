module

public import PiBase.Properties.Common

/-!
# Has a cut point (P000204)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is connected and `X \ {p}` is not connected for some `p`. -/
@[pibase topology P000204]
class HasCutPoint (X : Type*) [TopologicalSpace X] : Prop extends PreconnectedSpace X where
  exists_cutPoint : ∃ p : X, ¬IsPreconnected ({p}ᶜ : Set X)

end PiBase
