module

public import Mathlib

/-!
# T000146: $T_3$ ⇒ Regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_3$ ⇒ Regular -/
@[pibase topology T000146]
theorem regularSpace_of_t3Space (X : Type*) [TopologicalSpace X] [T3Space X] :
    RegularSpace X :=
  inferInstance

end PiBase
