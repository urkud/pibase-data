module

public import Mathlib
public import PiBase.Properties.EmbeddableInEuclideanSpace

/-!
# T000460: Embeddable into Euclidean space ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Embeddable into Euclidean space ⇒ Metrizable -/
@[pibase topology T000460]
theorem metrizableSpace_of_embeddableInEuclideanSpace (X : Type*) [TopologicalSpace X]
    [EmbeddableInEuclideanSpace X] :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨n, f, hf⟩ := EmbeddableInEuclideanSpace.exists_embedding (X := X)
  exact hf.metrizableSpace

end PiBase
