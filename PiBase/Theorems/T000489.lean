module

public import Mathlib
public import PiBase.Properties.OrderableSpace
public import PiBase.Properties.OrdinalSpace

/-!
# T000489: Ordinal space ⇒ LOTS
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ordinal space ⇒ LOTS -/
@[pibase topology T000489]
theorem orderableSpace_of_ordinalSpace (X : Type*) [TopologicalSpace X] [OrdinalSpace X] :
    OrderableSpace X := by
  obtain ⟨_, -, h⟩ := OrdinalSpace.exists_order (X := X)
  exact ⟨_, h⟩

end PiBase
