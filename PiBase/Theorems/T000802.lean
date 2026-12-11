module

public import Mathlib
public import PiBase.Properties.StoneSpace
public import PiBase.Properties.StoneanSpace

/-!
# T000802: Stonean ⇒ Stone space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Stonean ⇒ Stone space -/
@[pibase topology T000802]
theorem stoneSpace_of_stoneanSpace (X : Type*) [TopologicalSpace X] [StoneanSpace X] :
    StoneSpace X :=
  ⟨⟩

end PiBase
