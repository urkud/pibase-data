module

public import Mathlib

/-!
# T000035: Completely regular ⇒ Regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Completely regular ⇒ Regular -/
@[pibase topology T000035]
theorem regularSpace_of_completelyRegularSpace (X : Type*) [TopologicalSpace X]
    [CompletelyRegularSpace X] :
    RegularSpace X :=
  inferInstance

end PiBase
