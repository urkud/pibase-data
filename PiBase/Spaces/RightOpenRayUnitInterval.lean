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
structure RightOpenRayUnitInterval where
  /-- a point of `[0,1]` -/
  val : unitInterval

instance : TopologicalSpace RightOpenRayUnitInterval :=
  generateFrom {S | ∃ a : ℝ, S = {x : RightOpenRayUnitInterval | a < x.val.val}}

end PiBase
