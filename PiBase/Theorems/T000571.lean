module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace

/-!
# T000571: Almost discrete ⇒ ¬Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ ¬Discrete -/
@[pibase topology T000571]
theorem not_discreteTopology_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] :
    ¬DiscreteTopology X := by
  intro h
  obtain ⟨p, hp, -⟩ := AlmostDiscreteSpace.exists_point (X := X)
  exact hp (isOpen_discrete _)

end PiBase
