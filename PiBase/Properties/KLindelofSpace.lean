module

public import PiBase.Properties.Common

/-!
# $k$-Lindelöf (P000128)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open $k$-cover has a countable $k$-subcover. -/
@[pibase topology P000128]
class KLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_countable : ∀ 𝒰 : Set (Set X), IsKCover 𝒰 → ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ IsKCover 𝒱

end PiBase
