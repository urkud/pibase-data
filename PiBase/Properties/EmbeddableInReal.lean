module

public import PiBase.Properties.Common

/-!
# Embeddable in $\mathbb R$ (P000097)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Homeomorphic to a subspace of `ℝ`. -/
@[pibase topology P000097]
class EmbeddableInReal (X : Type*) [TopologicalSpace X] : Prop where
  exists_embedding : ∃ f : X → ℝ, IsEmbedding f

end PiBase
