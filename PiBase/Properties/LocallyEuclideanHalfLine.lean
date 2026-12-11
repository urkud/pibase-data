module

public import PiBase.Properties.Common

/-!
# Locally a Euclidean half-line (P000241)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a neighborhood homeomorphic to `[0, ∞)`. -/
@[pibase topology P000241]
class LocallyEuclideanHalfLine (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, Nonempty (U ≃ₜ Ici (0 : ℝ))

end PiBase
