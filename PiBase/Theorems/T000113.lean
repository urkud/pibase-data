module

public import Mathlib

/-!
# T000113: $T_4$ ⇒ $T_{3 \\frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_4$ ⇒ $T_{3 \\frac{1}{2}}$ -/
@[pibase topology T000113]
theorem t35Space_of_t4Space (X : Type*) [TopologicalSpace X] [T4Space X] :
    T35Space X :=
  inferInstance

end PiBase
