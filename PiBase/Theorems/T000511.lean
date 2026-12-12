module

public import Mathlib
public import PiBase.Properties.SoberSpace

/-!
# T000511: Sober ⇒ Quasi-sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sober ⇒ Quasi-sober -/
@[pibase topology T000511]
theorem quasiSober_of_soberSpace (X : Type*) [TopologicalSpace X] [SoberSpace X] :
    QuasiSober X := by
  infer_instance

end PiBase
