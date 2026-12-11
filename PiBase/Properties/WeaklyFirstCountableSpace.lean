module

public import PiBase.Properties.Common

/-!
# Weakly first countable (P000228)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There are decreasing sequences `V x n ∋ x` such that `U` is open iff for each `x ∈ U` some
`V x n` is contained in `U`. -/
@[pibase topology P000228]
class WeaklyFirstCountableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_weakBase : ∃ V : X → ℕ → Set X, (∀ x, Antitone (V x) ∧ ∀ n, x ∈ V x n) ∧
    ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ n, V x n ⊆ U

end PiBase
