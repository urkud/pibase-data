module

public import PiBase.Properties.Common

/-!
# Locally Hausdorff (P000084)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a Hausdorff neighborhood. -/
@[pibase topology P000084]
class LocallyHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, T2Space U

end PiBase
