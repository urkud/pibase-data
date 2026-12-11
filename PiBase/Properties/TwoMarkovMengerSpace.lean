module

public import PiBase.Properties.Common

/-!
# 2-Markov Menger (P000072)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a winning strategy in the Menger game that depends only on the round
number and the two most recent moves of the first player. In round `0`, the "previous move" is
the current one. -/
@[pibase topology P000072]
class TwoMarkovMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_strategy : ∃ σ : ℕ → Set (Set X) → Set (Set X) → Set (Set X),
    (∀ n 𝒰' 𝒰, σ n 𝒰' 𝒰 ⊆ 𝒰 ∧ (σ n 𝒰' 𝒰).Finite) ∧
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenSetCover (𝒰 n)) →
      IsOpenSetCover (⋃ n, σ n (𝒰 (n - 1)) (𝒰 n))

end PiBase
