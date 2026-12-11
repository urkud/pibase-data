module

public import PiBase.Properties.Common

/-!
# W-space (P000187)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- For every `x`, the first player has a winning strategy in Gruenhage's game at `x`: in round
`n` the first player chooses a neighborhood `U n` of `x`, the second player chooses a point
`y n ∈ U n`, and the first player wins if `y` converges to `x`. -/
@[pibase topology P000187]
class WSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_strategy : ∀ x : X, ∃ σ : (n : ℕ) → (Fin n → X) → Set X, (∀ n h, σ n h ∈ 𝓝 x) ∧
    ∀ y : ℕ → X, (∀ n, y n ∈ σ n (fun i ↦ y i)) → Tendsto y atTop (𝓝 x)

end PiBase
