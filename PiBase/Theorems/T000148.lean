module

public import Mathlib

/-!
# T000148: Regular ∧ $T_0$ ⇒ $T_3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ∧ $T_0$ ⇒ $T_3$ -/
@[pibase topology T000148]
theorem t3Space_of_regularSpace_of_t0Space (X : Type*) [TopologicalSpace X] [RegularSpace X]
    [T0Space X] :
    T3Space X :=
  inferInstance

end PiBase
