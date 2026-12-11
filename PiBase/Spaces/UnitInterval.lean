module

public import Mathlib

/-!
# Unit interval $[0,1]$ (S000158)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000158** — Unit interval `[0,1]` with the subspace topology from `ℝ`. -/
@[pibase topology S000158]
abbrev UnitInterval := ↥unitInterval

end PiBase
