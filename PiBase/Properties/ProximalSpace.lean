module

public import PiBase.Properties.Common

/-!
# Proximal (P000076)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A completely regular space with a compatible uniformity for which the entourage-picker has
a winning strategy in Bell's proximal game: in round `n` the entourage-picker chooses an
entourage `D n`, and the point-picker chooses `x (n + 1) ∈ D n [x n]`. The entourage-picker wins
if `x` converges or `⋂ n, D n [x n] = ∅`. -/
@[pibase topology P000076]
class ProximalSpace (X : Type*) [t : TopologicalSpace X] : Prop
    extends CompletelyRegularSpace X where
  exists_strategy : ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧
    ∃ σ : (n : ℕ) → (Fin n → X) → Set (X × X), (∀ n h, σ n h ∈ @uniformity X u) ∧
      ∀ x : ℕ → X, (∀ n, (x n, x (n + 1)) ∈ σ n (fun i ↦ x i)) →
        (∃ y, Tendsto x atTop (@nhds X t y)) ∨ ⋂ n, {y | (x n, y) ∈ σ n (fun i ↦ x i)} = ∅

end PiBase
