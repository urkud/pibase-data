module

public import PiBase.Properties.Common

/-!
# Locally an $n$-Euclidean half-space (P000236)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- For some `n`, each point has a neighborhood homeomorphic to an open subset of `ℝⁿ₊`. -/
@[pibase topology P000236]
class LocallyNEuclideanHalfSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_dim : ∃ n : ℕ, ∀ x : X, ∃ (U : Set X) (V : Set (halfSpace n)),
    U ∈ 𝓝 x ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

end PiBase
