module

public import Mathlib
public import PiBase.Properties.CountablyInfinite

/-!
# T000454: Countably infinite ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably infinite ⇒ Countable -/
@[pibase topology T000454]
theorem countable_of_countablyInfinite (X : Type*) [TopologicalSpace X] [PiBase.CountablyInfinite X] :
    Countable X :=
  inferInstance

end PiBase
