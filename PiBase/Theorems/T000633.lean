module

public import Mathlib
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.HomogeneousSpace

/-!
# T000633: Homogeneous ∧ Has a closed point ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Homogeneous ∧ Has a closed point ⇒ $T_1$ -/
@[pibase topology T000633]
theorem t1Space_of_homogeneousSpace_of_hasClosedPoint (X : Type*) [TopologicalSpace X]
    [HomogeneousSpace X] [HasClosedPoint X] :
    T1Space X := by
  obtain ⟨x, hx⟩ := HasClosedPoint.exists_isClosed (X := X)
  refine ⟨fun y => ?_⟩
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.exists_homeomorph x y
  have := φ.isClosedMap _ hx
  simpa [hφ] using this

end PiBase
