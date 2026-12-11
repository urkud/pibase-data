module

public import PiBase.Properties.Common

/-!
# Locally $1$-Euclidean (P000155)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a neighborhood homeomorphic to `ℝ`. -/
@[pibase topology P000155]
class LocallyOneEuclideanSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, Nonempty (U ≃ₜ ℝ)

end PiBase
