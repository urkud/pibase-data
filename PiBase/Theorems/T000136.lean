module

public import Mathlib

/-!
# T000136: Weakly locally compact ∧ Regular ⇒ Baire
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ Regular ⇒ Baire -/
@[pibase topology T000136]
theorem baireSpace_of_weaklyLocallyCompactSpace_of_regularSpace (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [RegularSpace X] :
    BaireSpace X :=
  inferInstance

end PiBase
