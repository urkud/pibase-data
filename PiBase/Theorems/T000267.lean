module

public import Mathlib

/-!
# T000267: Alexandrov ∧ $T_1$ ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ∧ $T_1$ ⇒ Discrete -/
@[pibase topology T000267]
theorem discreteTopology_of_alexandrovDiscrete_of_t1Space (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] [T1Space X] :
    DiscreteTopology X :=
  inferInstance

end PiBase
