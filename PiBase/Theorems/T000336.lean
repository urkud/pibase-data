module

public import Mathlib

/-!
# T000336: $T_5$ ⇒ Completely normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_5$ ⇒ Completely normal -/
@[pibase topology T000336]
theorem completelyNormalSpace_of_t5Space (X : Type*) [TopologicalSpace X] [T5Space X] :
    CompletelyNormalSpace X :=
  inferInstance

end PiBase
