module

public import Mathlib

/-!
# T000335: $T_4$ ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_4$ ⇒ Normal -/
@[pibase topology T000335]
theorem normalSpace_of_t4Space (X : Type*) [TopologicalSpace X] [T4Space X] :
    NormalSpace X :=
  inferInstance

end PiBase
