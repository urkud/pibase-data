module

public import Mathlib

/-!
# T000149: $T_{3 \\frac{1}{2}}$ ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_{3 \\frac{1}{2}}$ ⇒ Completely regular -/
@[pibase topology T000149]
theorem completelyRegularSpace_of_t35Space (X : Type*) [TopologicalSpace X] [T35Space X] :
    CompletelyRegularSpace X :=
  inferInstance

end PiBase
