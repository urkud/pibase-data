module

public import PiBase.Properties.Common

/-!
# Embeddable into Euclidean space (P000184)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Homeomorphic to a subspace of some `ℝⁿ`. -/
@[pibase topology P000184]
class EmbeddableInEuclideanSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_embedding : ∃ (n : ℕ) (f : X → Fin n → ℝ), IsEmbedding f

end PiBase
