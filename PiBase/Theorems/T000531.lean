module

public import Mathlib
public import PiBase.Properties.StoneSpace

/-!
# T000531: Stone space ⇒ Spectral
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Stone space ⇒ Spectral -/
@[pibase topology T000531]
theorem spectralSpace_of_stoneSpace (X : Type*) [TopologicalSpace X] [StoneSpace X] :
    SpectralSpace X := by
  have : PrespectralSpace X :=
    .of_isTopologicalBasis isTopologicalBasis_isClopen fun U hU ↦ hU.isClosed.isCompact
  exact {}

end PiBase
