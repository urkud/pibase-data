module

public import PiBase.Properties.Common

/-!
# Strongly Choquet (P000206)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a winning strategy in the strong Choquet game: in round `n` the first
player chooses a point `x n` and an open set `U n ∋ x n` inside the previous move of the second
player, and the second player chooses an open set `V n` with `x n ∈ V n ⊆ U n`. The second player
wins if `⋂ n, U n` is nonempty. -/
@[pibase topology P000206]
class StronglyChoquetSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_strategy : ∃ σ : (n : ℕ) → (Fin (n + 1) → X × Set X) → Set X,
    (∀ n h, IsOpen (h (Fin.last n)).2 → (h (Fin.last n)).1 ∈ (h (Fin.last n)).2 →
      IsOpen (σ n h) ∧ (h (Fin.last n)).1 ∈ σ n h ∧ σ n h ⊆ (h (Fin.last n)).2) ∧
    ∀ m : ℕ → X × Set X, (∀ n, IsOpen (m n).2 ∧ (m n).1 ∈ (m n).2) →
      (∀ n, (m (n + 1)).2 ⊆ σ n (fun i ↦ m i)) → (⋂ n, (m n).2).Nonempty

end PiBase
