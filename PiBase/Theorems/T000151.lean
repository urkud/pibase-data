module

public import Mathlib

/-!
# T000151: Completely regular ∧ $T_0$ ⇒ $T_{3 \\frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Completely regular ∧ $T_0$ ⇒ $T_{3 \\frac{1}{2}}$ -/
@[pibase topology T000151]
theorem t35Space_of_completelyRegularSpace_of_t0Space (X : Type*) [TopologicalSpace X]
    [CompletelyRegularSpace X] [T0Space X] :
    T35Space X :=
  ⟨⟩

end PiBase
