module

public import Mathlib

/-!
# T000096: Hyperconnected ⇒ Extremally disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ⇒ Extremally disconnected -/
@[pibase topology T000096]
theorem extremallyDisconnected_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] :
    ExtremallyDisconnected X :=
  inferInstance

end PiBase
