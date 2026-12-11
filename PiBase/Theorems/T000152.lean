module

public import Mathlib

/-!
# T000152: $T_6$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_6$ ⇒ $T_1$ -/
@[pibase topology T000152]
theorem t1Space_of_t6Space (X : Type*) [TopologicalSpace X] [T6Space X] :
    T1Space X :=
  inferInstance

end PiBase
