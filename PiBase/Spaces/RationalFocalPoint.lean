module

public import Mathlib

/-!
# $\mathbb Q$ extended by a focal point (S000050)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000050** — `ℚ` extended by a focal point `∞` (modeled by `none : Option ℚ`):
`ℚ` is open with its usual topology and the only neighborhood of `∞` is the whole space. -/
@[pibase topology S000050]
structure RationalFocalPoint where
  /-- a point of `Option ℚ` (`none` is the focal point `∞`) -/
  val : Option ℚ

instance : TopologicalSpace RationalFocalPoint :=
  generateFrom {S | ∃ V : Set ℚ, IsOpen V ∧ S = {x : RationalFocalPoint | ∃ q ∈ V, x.val = some q}}

end PiBase
