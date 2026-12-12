module

public import Mathlib
public import PiBase.Properties.EmbeddableInEuclideanSpace
public import PiBase.Properties.EmbeddableInReal

/-!
# T000231: Embeddable in $\mathbb R$ ⇒ Embeddable into Euclidean space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Embeddable in $\mathbb R$ ⇒ Embeddable into Euclidean space -/
@[pibase topology T000231]
theorem embeddableInEuclideanSpace_of_embeddableInReal (X : Type*) [TopologicalSpace X]
    [EmbeddableInReal X] :
    EmbeddableInEuclideanSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInReal.exists_embedding (X := X)
  exact ⟨1, _, (Homeomorph.funUnique (Fin 1) ℝ).symm.isEmbedding.comp hf⟩

end PiBase
