module

public import Mathlib

/-!
# T000032: $T_{2 \\frac{1}{2}}$ ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_{2 \\frac{1}{2}}$ ⇒ $T_2$ -/
@[pibase topology T000032]
theorem t2Space_of_t25Space (X : Type*) [TopologicalSpace X] [T25Space X] :
    T2Space X :=
  inferInstance

end PiBase
