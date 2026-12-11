module

public import Mathlib

/-!
# T000036: Completely normal ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Completely normal ⇒ Normal -/
@[pibase topology T000036]
theorem normalSpace_of_completelyNormalSpace (X : Type*) [TopologicalSpace X]
    [CompletelyNormalSpace X] :
    NormalSpace X :=
  inferInstance

end PiBase
