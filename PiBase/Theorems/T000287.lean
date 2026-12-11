module

public import Mathlib

/-!
# T000287: $T_1$ ⇒ $R_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ⇒ $R_0$ -/
@[pibase topology T000287]
theorem r0Space_of_t1Space (X : Type*) [TopologicalSpace X] [T1Space X] :
    R0Space X :=
  inferInstance

end PiBase
