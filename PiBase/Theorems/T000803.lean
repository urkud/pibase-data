module

public import Mathlib
public import PiBase.Properties.StoneanSpace

/-!
# T000803: Stonean ⇒ Extremally disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Stonean ⇒ Extremally disconnected -/
@[pibase topology T000803]
theorem extremallyDisconnected_of_stoneanSpace (X : Type*) [TopologicalSpace X] [PiBase.StoneanSpace X] :
    ExtremallyDisconnected X :=
  inferInstance

end PiBase
