module

public import PiBase.Properties.Common

/-!
# Realcompact (P000162)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- Homeomorphic to a closed subspace of some power `ℝ^Γ`.

The index type lives in the universe of `X`; this is not a restriction, since one can take
`Γ = C(X, ℝ)`. -/
@[pibase topology P000162]
class RealcompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_closedEmbedding : ∃ (Γ : Type u) (f : X → Γ → ℝ), IsClosedEmbedding f

end PiBase
