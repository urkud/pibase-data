module

public import Mathlib

/-!
# Right "open-ray" topology on $\omega+1$ (S000160)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000160** — Right "open-ray" topology on `ω + 1`: the open sets are `X` and the rays
`(a, ω]`. -/
@[pibase topology S000160]
abbrev RightOpenRayOmegaPlus1 := WithTopology (WithTop ℕ) <|
  generateFrom {S | ∃ a : WithTop ℕ, S = {x : (WithTop ℕ) | a < x}}

end PiBase
