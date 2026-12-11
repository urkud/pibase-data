module

public import PiBase.Properties.Common

/-!
# Cut point space (P000205)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is nonempty and connected, and `X \ {p}` is not connected for every `p`. -/
@[pibase topology P000205]
class CutPointSpace (X : Type*) [TopologicalSpace X] : Prop extends PreconnectedSpace X where
  nonempty : Nonempty X
  not_isPreconnected : ∀ p : X, ¬IsPreconnected ({p}ᶜ : Set X)

end PiBase
