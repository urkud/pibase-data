module

public import Mathlib

/-!
# T000283: $R_1$ ∧ $T_0$ ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_1$ ∧ $T_0$ ⇒ $T_2$ -/
@[pibase topology T000283]
theorem t2Space_of_r1Space_of_t0Space (X : Type*) [TopologicalSpace X] [R1Space X] [T0Space X] :
    T2Space X :=
  inferInstance

end PiBase
