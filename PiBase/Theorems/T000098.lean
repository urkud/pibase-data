module

public import Mathlib

/-!
# T000098: $T_4$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_4$ ⇒ $T_1$ -/
@[pibase topology T000098]
theorem t1Space_of_t4Space (X : Type*) [TopologicalSpace X] [T4Space X] :
    T1Space X :=
  inferInstance

end PiBase
