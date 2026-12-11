module

public import Mathlib

/-!
# T000154: $T_6$ ⇒ $T_5$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_6$ ⇒ $T_5$ -/
@[pibase topology T000154]
theorem t5Space_of_t6Space (X : Type*) [TopologicalSpace X] [T6Space X] :
    T5Space X :=
  inferInstance

end PiBase
