module

public import Mathlib

/-!
# T000281: $T_2$ ⇒ $R_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ⇒ $R_1$ -/
@[pibase topology T000281]
theorem r1Space_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    R1Space X :=
  inferInstance

end PiBase
