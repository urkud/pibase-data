module

public import Mathlib

/-!
# Right "open-ray" topology on $\omega_1$ (S000221)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The underlying set of `RightOpenRayOmega1`. -/
abbrev RightOpenRayOmega1.Carrier := {x : Ordinal.{0} // x < ω₁}

/-- **S000221** — Right "open-ray" topology on `ω₁`: the topology whose open sets are `X`
and all open rays `(α, →)`. -/
@[pibase topology S000221]
abbrev RightOpenRayOmega1 := WithTopology RightOpenRayOmega1.Carrier <|
  generateFrom {S | ∃ α : Ordinal.{0}, S = {x : RightOpenRayOmega1.Carrier | α < x.val}}

end PiBase
