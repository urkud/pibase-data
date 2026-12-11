module

public import Mathlib
public import PiBase.Spaces.IndiscreteTwoPoint

/-!
# Double pointed reals (S000054)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000054** — Double pointed reals: the product of `ℝ` (S000025) and the indiscrete
two-point space (S000004). -/
@[pibase topology S000054]
abbrev DoublePointedReals := ℝ × IndiscreteTwoPoint

end PiBase
