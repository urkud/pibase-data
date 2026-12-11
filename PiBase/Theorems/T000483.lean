module

public import Mathlib
public import PiBase.Properties.ContinuumSpace

/-!
# T000483: Continuum ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Continuum ⇒ Connected -/
@[pibase topology T000483]
theorem preconnectedSpace_of_continuumSpace (X : Type*) [TopologicalSpace X] [PiBase.ContinuumSpace X] :
    PreconnectedSpace X :=
  inferInstance

end PiBase
