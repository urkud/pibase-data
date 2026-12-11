module

public import PiBase.Properties.Common

/-!
# Locally a Euclidean half-space (P000235)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a neighborhood homeomorphic to an open subset of some half-space `ℝⁿ₊`. -/
@[pibase topology P000235]
class LocallyEuclideanHalfSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ (n : ℕ) (U : Set X) (V : Set (halfSpace n)),
    U ∈ 𝓝 x ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

end PiBase
