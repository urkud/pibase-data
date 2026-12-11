module

public import Mathlib
public import PiBase.Properties.SoberSpace

/-!
# T000174: Sober ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sober ⇒ $T_0$ -/
@[pibase topology T000174]
theorem t0Space_of_soberSpace (X : Type*) [TopologicalSpace X] [PiBase.SoberSpace X] :
    T0Space X :=
  inferInstance

end PiBase
