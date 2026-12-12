module

public import Mathlib
public import PiBase.Theorems.T000703
public import PiBase.Properties.LocallyArcConnectedSpace
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace

/-!
# T000704: Locally arc connected ⇒ Locally injectively path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally arc connected ⇒ Locally injectively path connected

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T704/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000704]
theorem locallyInjectivelyPathConnectedSpace_of_locallyArcConnectedSpace (X : Type*)
    [TopologicalSpace X] [LocallyArcConnectedSpace X] :
    LocallyInjectivelyPathConnectedSpace X := by
  obtain ⟨h⟩ := ‹LocallyArcConnectedSpace X›
  refine ⟨h.of_isOpen_of_subset (fun U hU ↦ hU.1) fun U hU ↦ ⟨hU.1, ?_⟩⟩
  have := hU.2
  exact injectivelyPathConnectedSpace_of_arcConnectedSpace _

end PiBase
