module

public import Mathlib
public import PiBase.Properties.StoneanSpace

/-!
# T000126: Compact ∧ $T_2$ ∧ Extremally disconnected ⇒ Stonean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ∧ $T_2$ ∧ Extremally disconnected ⇒ Stonean -/
@[pibase topology T000126]
theorem stoneanSpace_of_compactSpace_of_t2Space_of_extremallyDisconnected (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] :
    StoneanSpace X :=
  ⟨⟩

end PiBase
