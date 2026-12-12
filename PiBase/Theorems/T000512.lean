module

public import Mathlib
public import PiBase.Properties.SoberSpace

/-!
# T000512: Quasi-sober ∧ $T_0$ ⇒ Sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Quasi-sober ∧ $T_0$ ⇒ Sober -/
@[pibase topology T000512]
theorem soberSpace_of_quasiSober_of_t0Space (X : Type*) [TopologicalSpace X] [QuasiSober X]
    [T0Space X] :
    SoberSpace X := by
  exact {}

end PiBase
