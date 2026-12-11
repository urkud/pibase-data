module

public import PiBase.Properties.Common

/-!
# Weakly countably compact (P000021)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every infinite set has a limit point. -/
@[pibase topology P000021]
class WeaklyCountablyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_accPt : ∀ A : Set X, A.Infinite → ∃ x, AccPt x (𝓟 A)

end PiBase
