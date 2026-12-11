module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace

/-!
# T000078: Biconnected ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Biconnected ⇒ Connected -/
@[pibase topology T000078]
theorem preconnectedSpace_of_biconnectedSpace (X : Type*) [TopologicalSpace X] [PiBase.BiconnectedSpace X] :
    PreconnectedSpace X :=
  inferInstance

end PiBase
