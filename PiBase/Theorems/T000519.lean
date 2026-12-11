module

public import Mathlib

/-!
# T000519: $R_1$ ⇒ Quasi-sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_1$ ⇒ Quasi-sober -/
@[pibase topology T000519]
theorem quasiSober_of_r1Space (X : Type*) [TopologicalSpace X] [R1Space X] :
    QuasiSober X :=
  inferInstance

end PiBase
