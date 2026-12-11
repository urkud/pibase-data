module

public import Mathlib
public import PiBase.Properties.ExhaustibleByCompacts

/-!
# T000009: Compact ⇒ Exhaustible by compacts
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ⇒ Exhaustible by compacts -/
@[pibase topology T000009]
theorem exhaustibleByCompacts_of_compactSpace (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    ExhaustibleByCompacts X :=
  ⟨⟩

end PiBase
