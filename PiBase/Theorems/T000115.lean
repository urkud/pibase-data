module

public import Mathlib

/-!
# T000115: $T_{3 \\frac{1}{2}}$ ⇒ $T_3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_{3 \\frac{1}{2}}$ ⇒ $T_3$ -/
@[pibase topology T000115]
theorem t3Space_of_t35Space (X : Type*) [TopologicalSpace X] [T35Space X] :
    T3Space X :=
  inferInstance

end PiBase
