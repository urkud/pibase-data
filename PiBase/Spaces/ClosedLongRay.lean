module

public import Mathlib
public import PiBase.Spaces.LongRay

/-!
# Closed long ray (S000039)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000039** — Closed long ray: the one-point compactification of the long ray,
i.e. the long ray together with a maximum point, with its order topology. -/
@[pibase topology S000039]
abbrev ClosedLongRay := WithTop LongRay

instance : TopologicalSpace ClosedLongRay := Preorder.topology ClosedLongRay

end PiBase
