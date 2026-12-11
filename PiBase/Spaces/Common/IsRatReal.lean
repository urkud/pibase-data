module

public import Mathlib

/-!
# `IsRatReal`

An auxiliary construction shared by several spaces.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- A real number is rational. -/
def IsRatReal (r : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = r

end PiBase
