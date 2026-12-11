module

public import Mathlib

/-!
# T000156: Perfectly normal ⇒ Completely normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Perfectly normal ⇒ Completely normal -/
@[pibase topology T000156]
theorem completelyNormalSpace_of_perfectlyNormalSpace (X : Type*) [TopologicalSpace X]
    [PerfectlyNormalSpace X] :
    CompletelyNormalSpace X :=
  inferInstance

end PiBase
