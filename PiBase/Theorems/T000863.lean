module

public import Mathlib
public import PiBase.Properties.HasOpenConnectedComponents

/-!
# T000863: Locally connected ⇒ Has open connected components
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally connected ⇒ Has open connected components

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T863/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000863]
theorem hasOpenConnectedComponents_of_locallyConnectedSpace (X : Type*) [TopologicalSpace X]
    [LocallyConnectedSpace X] :
    HasOpenConnectedComponents X := by
  exact ⟨fun x => isOpen_connectedComponent⟩

end PiBase
