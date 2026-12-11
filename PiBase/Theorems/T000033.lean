module

public import Mathlib

/-!
# T000033: $T_3$ ⇒ $T_{2 \\frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_3$ ⇒ $T_{2 \\frac{1}{2}}$ -/
@[pibase topology T000033]
theorem t25Space_of_t3Space (X : Type*) [TopologicalSpace X] [T3Space X] :
    T25Space X :=
  inferInstance

end PiBase
