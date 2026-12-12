module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace

/-!
# T000693: Extremally disconnected ⇒ Basically disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Extremally disconnected ⇒ Basically disconnected

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T693/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000693]
theorem basicallyDisconnectedSpace_of_extremallyDisconnected (X : Type*) [TopologicalSpace X]
    [ExtremallyDisconnected X] :
    BasicallyDisconnectedSpace X := by
  exact ⟨fun f ↦ ExtremallyDisconnected.open_closure _ (isOpen_lt continuous_const f.continuous)⟩

end PiBase
