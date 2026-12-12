module

public import Mathlib
public import PiBase.Properties.LocallyOneEuclideanSpace

/-!
# T000757: Empty ⇒ Locally $1$-Euclidean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Empty ⇒ Locally $1$-Euclidean -/
@[pibase topology T000757]
theorem locallyOneEuclideanSpace_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    LocallyOneEuclideanSpace X := by
  exact ⟨fun x => (IsEmpty.false x).elim⟩


end PiBase
