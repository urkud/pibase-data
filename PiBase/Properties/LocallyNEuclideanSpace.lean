module

public import PiBase.Properties.Common

/-!
# Locally $n$-Euclidean (P000123)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- For some `n`, each point has a neighborhood homeomorphic to an open subset of `ℝⁿ`. -/
@[pibase topology P000123]
class LocallyNEuclideanSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_dim : ∃ n : ℕ, ∀ x : X, ∃ (U : Set X) (V : Set (Fin n → ℝ)),
    U ∈ 𝓝 x ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

end PiBase
