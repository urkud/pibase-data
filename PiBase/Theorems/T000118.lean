module

public import Mathlib

/-!
# T000118: $T_2$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ⇒ $T_1$ -/
@[pibase topology T000118]
theorem t1Space_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    T1Space X :=
  inferInstance

end PiBase
