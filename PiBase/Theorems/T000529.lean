module

public import Mathlib
public import PiBase.Properties.StoneSpace

/-!
# T000529: Compact ∧ $T_2$ ∧ Totally disconnected ⇒ Stone space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ∧ $T_2$ ∧ Totally disconnected ⇒ Stone space -/
@[pibase topology T000529]
theorem stoneSpace_of_compactSpace_of_t2Space_of_totallyDisconnectedSpace (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    StoneSpace X :=
  ⟨⟩

end PiBase
