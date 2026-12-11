module

public import Mathlib

/-!
# T000037: Normal ∧ $R_0$ ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Normal ∧ $R_0$ ⇒ Completely regular -/
@[pibase topology T000037]
theorem completelyRegularSpace_of_normalSpace_of_r0Space (X : Type*) [TopologicalSpace X]
    [NormalSpace X] [R0Space X] :
    CompletelyRegularSpace X :=
  inferInstance

end PiBase
