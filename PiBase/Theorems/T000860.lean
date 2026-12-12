module

public import Mathlib
public import PiBase.Properties.HasOpenPathComponents
public import PiBase.Properties.PrepathConnectedSpace

/-!
# T000860: Path connected ⇒ Has open path components
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Path connected ⇒ Has open path components

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T860/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000860]
theorem hasOpenPathComponents_of_prepathConnectedSpace (X : Type*) [TopologicalSpace X]
    [PrepathConnectedSpace X] :
    HasOpenPathComponents X := by
  refine ⟨fun x => ?_⟩
  have : pathComponent x = Set.univ :=
    Set.eq_univ_of_forall fun y => PrepathConnectedSpace.joined x y
  rw [this]
  exact isOpen_univ

end PiBase
