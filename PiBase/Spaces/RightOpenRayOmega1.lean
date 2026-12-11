module

public import Mathlib

/-!
# Right "open-ray" topology on $\omega_1$ (S000221)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000221** — Right "open-ray" topology on `ω₁`: the topology whose open sets are `X`
and all open rays `(α, →)`. -/
@[pibase topology S000221]
structure RightOpenRayOmega1 where
  /-- an ordinal below `ω₁` -/
  val : Ordinal.{0}
  /-- proof the ordinal is below `ω₁` -/
  lt : val < ω₁

instance : TopologicalSpace RightOpenRayOmega1 :=
  generateFrom {S | ∃ α : Ordinal.{0}, S = {x : RightOpenRayOmega1 | α < x.val}}

end PiBase
