module

public import Mathlib

/-!
# T000246: Weakly locally compact ∧ Regular ⇒ Locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ Regular ⇒ Locally compact -/
@[pibase topology T000246]
theorem locallyCompactSpace_of_weaklyLocallyCompactSpace_of_regularSpace (X : Type*)
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [RegularSpace X] :
    LocallyCompactSpace X :=
  inferInstance

end PiBase
