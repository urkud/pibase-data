module

public import PiBase.Properties.Common

/-!
# Eberlein compact (P000091)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- A compact space homeomorphic to a subspace of a $Σ^*$-product of real lines
`{x : Γ → ℝ | ∀ ε > 0, {α | ε ≤ |x α|}.Finite}`. -/
@[pibase topology P000091]
class EberleinCompactSpace (X : Type u) [TopologicalSpace X] : Prop extends CompactSpace X where
  exists_embedding : ∃ (Γ : Type u) (f : X → Γ → ℝ), IsEmbedding f ∧
    ∀ x, ∀ ε > 0, {α | ε ≤ |f x α|}.Finite

end PiBase
