module

public import Mathlib
public import PiBase.Properties.CechCompleteSpace

/-!
# T000610: Čech complete ⇒ $T_{3 \\frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Čech complete ⇒ $T_{3 \\frac{1}{2}}$ -/
@[pibase topology T000610]
theorem t35Space_of_cechCompleteSpace (X : Type*) [TopologicalSpace X] [PiBase.CechCompleteSpace X] :
    T35Space X :=
  inferInstance

end PiBase
