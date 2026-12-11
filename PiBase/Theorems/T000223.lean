module

public import Mathlib

/-!
# T000223: Countably compact ∧ Sequential ⇒ Sequentially compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably compact ∧ Sequential ⇒ Sequentially compact -/
@[pibase topology T000223]
theorem seqCompactSpace_of_countablyCompactSpace_of_sequentialSpace (X : Type*)
    [TopologicalSpace X] [CountablyCompactSpace X] [SequentialSpace X] :
    SeqCompactSpace X :=
  inferInstance

end PiBase
