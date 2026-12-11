module

public import Mathlib

/-!
# T000119: $T_1$ ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ⇒ $T_0$ -/
@[pibase topology T000119]
theorem t0Space_of_t1Space (X : Type*) [TopologicalSpace X] [T1Space X] :
    T0Space X :=
  inferInstance

end PiBase
