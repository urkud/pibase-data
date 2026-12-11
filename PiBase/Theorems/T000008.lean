module

public import Mathlib
public import PiBase.Properties.ExhaustibleByCompacts

/-!
# T000008: Exhaustible by compacts ⇒ Weakly locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Exhaustible by compacts ⇒ Weakly locally compact -/
@[pibase topology T000008]
theorem weaklyLocallyCompactSpace_of_exhaustibleByCompacts (X : Type*) [TopologicalSpace X] [PiBase.ExhaustibleByCompacts X] :
    WeaklyLocallyCompactSpace X :=
  inferInstance

end PiBase
