module

public import Mathlib
public import PiBase.Properties.HasOpenConnectedComponents

/-!
# T000864: Connected ⇒ Has open connected components
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ⇒ Has open connected components

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T864/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000864]
theorem hasOpenConnectedComponents_of_preconnectedSpace (X : Type*) [TopologicalSpace X]
    [PreconnectedSpace X] :
    HasOpenConnectedComponents X := by
  refine ⟨fun x => ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ x]
  exact isOpen_univ

end PiBase
