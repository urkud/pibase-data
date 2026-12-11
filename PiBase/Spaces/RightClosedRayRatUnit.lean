module

public import Mathlib

/-!
# Right "closed-ray" topology on $[0,1]\cap\mathbb Q$ (S000150)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000150** — Right "closed-ray" topology on `[0,1] ∩ ℚ`: the open sets are the
upward-closed sets (the Alexandrov topology). -/
@[pibase topology S000150]
abbrev RightClosedRayRatUnit := Topology.WithUpperSet {q : ℚ // 0 ≤ q ∧ q ≤ 1}

end PiBase
