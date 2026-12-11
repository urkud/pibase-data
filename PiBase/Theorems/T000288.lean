module

public import Mathlib

/-!
# T000288: $R_0$ ∧ $T_0$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_0$ ∧ $T_0$ ⇒ $T_1$ -/
@[pibase topology T000288]
theorem t1Space_of_r0Space_of_t0Space (X : Type*) [TopologicalSpace X] [R0Space X] [T0Space X] :
    T1Space X :=
  inferInstance

end PiBase
