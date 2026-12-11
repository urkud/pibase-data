module

public import PiBase.Properties.Common

/-!
# Fully normal (P000034)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has an open star refinement. -/
@[pibase topology P000034]
class FullyNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_starRefinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ IsStarRefinement 𝒱 𝒰

end PiBase
