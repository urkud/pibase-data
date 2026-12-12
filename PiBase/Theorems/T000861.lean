module

public import Mathlib
public import PiBase.Properties.HasOpenPathComponents

/-!
# T000861: Locally path connected ⇒ Has open path components
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally path connected ⇒ Has open path components

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T861/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000861]
theorem hasOpenPathComponents_of_locallyPathConnectedSpace (X : Type*) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] :
    HasOpenPathComponents X := by
  refine ⟨fun x => ?_⟩
  rw [← pathComponentIn_univ]
  exact (locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mp ‹_› x _ isOpen_univ)

end PiBase
