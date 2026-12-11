module

public import Mathlib

/-!
# T000286: $R_1$ ⇒ $R_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_1$ ⇒ $R_0$ -/
@[pibase topology T000286]
theorem r0Space_of_r1Space (X : Type*) [TopologicalSpace X] [R1Space X] :
    R0Space X :=
  inferInstance

end PiBase
