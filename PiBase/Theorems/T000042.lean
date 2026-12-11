module

public import Mathlib

/-!
# T000042: Discrete ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ $T_1$ -/
@[pibase topology T000042]
theorem t1Space_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    T1Space X :=
  inferInstance

end PiBase
