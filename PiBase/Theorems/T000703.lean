module

public import Mathlib
public import PiBase.Properties.ArcConnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace

/-!
# T000703: Arc connected ⇒ Injectively path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Arc connected ⇒ Injectively path connected

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T703/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000703]
theorem injectivelyPathConnectedSpace_of_arcConnectedSpace (X : Type*) [TopologicalSpace X]
    [ArcConnectedSpace X] :
    InjectivelyPathConnectedSpace X := by
  exact ⟨fun x y hxy ↦ by
    obtain ⟨γ, hγ⟩ := ArcConnectedSpace.exists_arc x y hxy
    exact ⟨γ, hγ.injective⟩⟩

end PiBase
