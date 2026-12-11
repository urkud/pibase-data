module

public import Mathlib

/-!
# T000650: Noetherian ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ⇒ Compact -/
@[pibase topology T000650]
theorem compactSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    CompactSpace X :=
  inferInstance

end PiBase
