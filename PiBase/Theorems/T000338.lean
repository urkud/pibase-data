module

public import Mathlib

/-!
# T000338: $T_6$ ⇒ Perfectly normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_6$ ⇒ Perfectly normal -/
@[pibase topology T000338]
theorem perfectlyNormalSpace_of_t6Space (X : Type*) [TopologicalSpace X] [T6Space X] :
    PerfectlyNormalSpace X :=
  inferInstance

end PiBase
