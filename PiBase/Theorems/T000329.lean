module

public import Mathlib
public import PiBase.Properties.LocallyEuclideanHalfSpace
public import PiBase.Properties.LocallyMetrizableSpace

/-!
# T000329: Locally a Euclidean half-space ⇒ Locally metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally a Euclidean half-space ⇒ Locally metrizable -/
@[pibase topology T000329]
theorem locallyMetrizableSpace_of_locallyEuclideanHalfSpace (X : Type*) [TopologicalSpace X]
    [LocallyEuclideanHalfSpace X] :
    LocallyMetrizableSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, U, V, hU, -, ⟨e⟩⟩ := LocallyEuclideanHalfSpace.exists_nhds x
  exact ⟨U, hU, e.isEmbedding.metrizableSpace⟩

end PiBase
