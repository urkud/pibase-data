module

public import Mathlib

/-!
# Right "open-ray" topology on $[0,1]$ (S000159)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000159** — Right "open-ray" topology on `[0,1]`: the open sets are `X` and the rays
`(a, 1]`. -/
@[pibase topology S000159]
abbrev RightOpenRayUnitInterval := WithTopology unitInterval <|
  generateFrom {S | ∃ a : ℝ, S = {x : unitInterval | a < x.val}}

end PiBase
