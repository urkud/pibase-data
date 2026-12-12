module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.HomogeneousSpace

/-!
# T000209: Has an isolated point ∧ Homogeneous ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has an isolated point ∧ Homogeneous ⇒ Discrete -/
@[pibase topology T000209]
theorem discreteTopology_of_hasIsolatedPoint_of_homogeneousSpace (X : Type*) [TopologicalSpace X]
    [HasIsolatedPoint X] [HomogeneousSpace X] :
    DiscreteTopology X := by
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen (X := X)
  refine discreteTopology_iff_isOpen_singleton.2 fun y ↦ ?_
  obtain ⟨φ, rfl⟩ := HomogeneousSpace.exists_homeomorph x y
  simpa using φ.isOpenMap _ hx


end PiBase
