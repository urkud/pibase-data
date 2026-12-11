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
structure RightOpenRayOmegaPlus1 where
  /-- a point of `ω + 1 = WithTop ℕ` -/
  val : WithTop ℕ

instance : TopologicalSpace RightOpenRayOmegaPlus1 :=
  generateFrom {S | ∃ a : WithTop ℕ, S = {x : RightOpenRayOmegaPlus1 | a < x.val}}

end PiBase
