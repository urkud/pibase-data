module

public import PiBase.Properties.Common

/-!
# Has a point with a unique neighborhood (P000202)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Some point has `X` as its only neighborhood. -/
@[pibase topology P000202]
class HasPointWithUniqueNeighborhood (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds_eq_top : ∃ p : X, 𝓝 p = ⊤

end PiBase
