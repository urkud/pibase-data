module

public import Mathlib

/-!
# T000122: $\\sigma$-compact ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\\sigma$-compact ⇒ Lindelöf -/
@[pibase topology T000122]
theorem lindelofSpace_of_sigmaCompactSpace (X : Type*) [TopologicalSpace X] [SigmaCompactSpace X] :
    LindelofSpace X :=
  inferInstance

end PiBase
