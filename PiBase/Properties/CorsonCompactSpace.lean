module

public import PiBase.Properties.Common

/-!
# Corson compact (P000077)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- A compact space homeomorphic to a subspace of a Σ-product of real lines
`{x : Γ → ℝ | {α | x α ≠ 0}.Countable}`. -/
@[pibase topology P000077]
class CorsonCompactSpace (X : Type u) [TopologicalSpace X] : Prop extends CompactSpace X where
  exists_embedding : ∃ (Γ : Type u) (f : X → Γ → ℝ), IsEmbedding f ∧
    ∀ x, {α | f x α ≠ 0}.Countable

end PiBase
