module

public import Mathlib

/-!
# Right ray topology on the reals (S000042)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000042** — Right ray topology on `ℝ`: the topology with basis the open right rays
`(y, ∞)`. -/
@[pibase topology S000042]
structure RightRayReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace RightRayReal :=
  generateFrom {S | ∃ y : ℝ, S = {x : RightRayReal | y < x.val}}

end PiBase
