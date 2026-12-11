module

public import PiBase.Properties.Common

/-!
# Well-based (P000174)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a neighborhood base that is totally ordered by inclusion. -/
@[pibase topology P000174]
class WellBasedSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_basis : ∀ x : X, ∃ B : Set (Set X), (𝓝 x).HasBasis (· ∈ B) id ∧ IsChain (· ⊆ ·) B

end PiBase
