module

public import Mathlib

/-!
# T000045: Extremally disconnected ∧ $T_2$ ⇒ Totally separated
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Extremally disconnected ∧ $T_2$ ⇒ Totally separated -/
@[pibase topology T000045]
theorem totallySeparatedSpace_of_extremallyDisconnected_of_t2Space (X : Type*)
    [TopologicalSpace X] [ExtremallyDisconnected X] [T2Space X] :
    TotallySeparatedSpace X :=
  inferInstance

end PiBase
