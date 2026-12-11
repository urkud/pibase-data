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
abbrev RationalFocalPoint := WithTopology (Option ℚ) <|
  generateFrom {S | ∃ V : Set ℚ, IsOpen V ∧ S = {x : (Option ℚ) | ∃ q ∈ V, x = some q}}

end PiBase
