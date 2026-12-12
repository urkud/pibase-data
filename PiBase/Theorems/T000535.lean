module

public import Mathlib
public import PiBase.Properties.LocallyEuclideanSpace
public import PiBase.Properties.LocallyNEuclideanSpace

/-!
# T000535: Locally $n$-Euclidean ⇒ Locally Euclidean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally $n$-Euclidean ⇒ Locally Euclidean -/
@[pibase topology T000535]
theorem locallyEuclideanSpace_of_locallyNEuclideanSpace (X : Type*) [TopologicalSpace X]
    [LocallyNEuclideanSpace X] :
    LocallyEuclideanSpace X := by
  obtain ⟨n, h⟩ := LocallyNEuclideanSpace.exists_dim (X := X)
  exact ⟨fun x ↦ ⟨n, h x⟩⟩

end PiBase
