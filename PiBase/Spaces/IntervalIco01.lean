module

public import Mathlib

/-!
# Interval $[0,1)$ (S000210)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000210** — Half-open interval `[0,1)` with the subspace topology from `ℝ`. -/
@[pibase topology S000210]
abbrev IntervalIco01 := ↥(Set.Ico (0 : ℝ) 1)

end PiBase
