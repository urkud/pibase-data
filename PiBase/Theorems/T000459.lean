module

public import Mathlib
public import PiBase.Properties.EmbeddableInEuclideanSpace

/-!
# T000459: Embeddable into Euclidean space ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Embeddable into Euclidean space ⇒ Second countable -/
@[pibase topology T000459]
theorem secondCountableTopology_of_embeddableInEuclideanSpace (X : Type*) [TopologicalSpace X]
    [EmbeddableInEuclideanSpace X] :
    SecondCountableTopology X := by
  obtain ⟨n, f, hf⟩ := EmbeddableInEuclideanSpace.exists_embedding (X := X)
  exact hf.isInducing.secondCountableTopology

end PiBase
