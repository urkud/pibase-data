module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1

/-!
# Right "closed-ray" topology on $\omega_1$ (S000220)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000220** — Right "closed-ray" topology on `ω₁`: the open sets are the upward-closed
sets (the Alexandrov topology). -/
@[pibase topology S000220]
abbrev RightClosedRayOmega1 := Topology.WithUpperSet OrdinalOmega1

end PiBase
