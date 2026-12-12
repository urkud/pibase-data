module

public import Mathlib
public import PiBase.Properties.CountablyManySelfMaps

/-!
# T000299: Finite ⇒ Countably-many continuous self-maps
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Countably-many continuous self-maps -/
@[pibase topology T000299]
theorem countablyManySelfMaps_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    CountablyManySelfMaps X := by
  constructor
  exact Function.Injective.countable (f := fun f : C(X, X) ↦ (f : X → X))
    DFunLike.coe_injective


end PiBase
