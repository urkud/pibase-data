module

public import Mathlib

/-!
# T000100: $T_5$ ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_5$ ⇒ $T_1$ -/
@[pibase topology T000100]
theorem t1Space_of_t5Space (X : Type*) [TopologicalSpace X] [T5Space X] :
    T1Space X :=
  inferInstance

end PiBase
