module

public import Mathlib
public import PiBase.Properties.LocallyEuclideanHalfSpace
public import PiBase.Properties.LocallyNEuclideanHalfSpace

/-!
# T000776: Locally an $n$-Euclidean half-space ⇒ Locally a Euclidean half-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally an $n$-Euclidean half-space ⇒ Locally a Euclidean half-space -/
@[pibase topology T000776]
theorem locallyEuclideanHalfSpace_of_locallyNEuclideanHalfSpace (X : Type*) [TopologicalSpace X]
    [LocallyNEuclideanHalfSpace X] :
    LocallyEuclideanHalfSpace X := by
  obtain ⟨n, h⟩ := LocallyNEuclideanHalfSpace.exists_dim (X := X)
  exact ⟨fun x => ⟨n, h x⟩⟩

end PiBase
