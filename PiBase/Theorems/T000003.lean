module

public import Mathlib

/-!
# T000003: Sequentially compact ⇒ Countably compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequentially compact ⇒ Countably compact -/
@[pibase topology T000003]
theorem countablyCompactSpace_of_seqCompactSpace (X : Type*) [TopologicalSpace X]
    [SeqCompactSpace X] :
    CountablyCompactSpace X :=
  inferInstance

end PiBase
