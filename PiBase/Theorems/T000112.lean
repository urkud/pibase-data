module

public import Mathlib

/-!
# T000112: $T_5$ ⇒ $T_4$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_5$ ⇒ $T_4$ -/
@[pibase topology T000112]
theorem t4Space_of_t5Space (X : Type*) [TopologicalSpace X] [T5Space X] :
    T4Space X :=
  inferInstance

end PiBase
