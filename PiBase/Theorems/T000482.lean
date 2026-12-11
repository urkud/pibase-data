module

public import Mathlib
public import PiBase.Properties.ContinuumSpace

/-!
# T000482: Continuum ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Continuum ⇒ Compact -/
@[pibase topology T000482]
theorem compactSpace_of_continuumSpace (X : Type*) [TopologicalSpace X] [PiBase.ContinuumSpace X] :
    CompactSpace X :=
  inferInstance

end PiBase
