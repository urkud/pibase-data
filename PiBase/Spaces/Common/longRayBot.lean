module

public import Mathlib
public import PiBase.Spaces.LongRay

/-!
# `longRayBot`

An auxiliary construction shared by several spaces.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- The minimum point `(0, 0)` of the long ray (S000038). -/
def longRayBot : LongRay :=
  toLex (⟨0, Ordinal.omega0_pos.trans omega0_lt_omega_one⟩, ⟨0, by constructor <;> norm_num⟩)

end PiBase
