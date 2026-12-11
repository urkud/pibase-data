module

public import PiBase.Properties.Common

/-!
# Locally Euclidean (P000122)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a neighborhood homeomorphic to an open subset of some `ℝⁿ`. -/
@[pibase topology P000122]
class LocallyEuclideanSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ (n : ℕ) (U : Set X) (V : Set (Fin n → ℝ)),
    U ∈ 𝓝 x ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

end PiBase
