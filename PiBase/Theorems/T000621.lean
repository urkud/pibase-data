module

public import Mathlib
public import PiBase.Properties.HasClosedPoint

/-!
# T000621: Has a closed point ⇒ ¬Empty
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a closed point ⇒ ¬Empty -/
@[pibase topology T000621]
theorem not_isEmpty_of_hasClosedPoint (X : Type*) [TopologicalSpace X] [HasClosedPoint X] :
    ¬IsEmpty X := by
  obtain ⟨x, -⟩ := HasClosedPoint.exists_isClosed (X := X)
  exact fun h => h.false x

end PiBase
