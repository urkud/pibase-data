module

public import Mathlib
public import PiBase.Spaces.Common.longRayBot
public import PiBase.Spaces.LongRay

/-!
# Open long ray (S000153)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- **S000153** — Open long ray: the long ray (S000038) with its first (minimum) point
removed, with the subspace topology. -/
@[pibase topology S000153]
abbrev OpenLongRay := {x : LongRay // x ≠ longRayBot}

end PiBase
