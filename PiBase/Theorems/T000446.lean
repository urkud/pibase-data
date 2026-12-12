module

public import Mathlib
public import PiBase.Properties.FixedPointProperty

/-!
# T000446: Fixed point property ⇒ ¬Empty
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fixed point property ⇒ ¬Empty -/
@[pibase topology T000446]
theorem not_isEmpty_of_fixedPointProperty (X : Type*) [TopologicalSpace X] [FixedPointProperty X] :
    ¬IsEmpty X := by
  intro hX
  obtain ⟨x, -⟩ := FixedPointProperty.exists_fixed (ContinuousMap.id X)
  exact hX.false x

end PiBase
