module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1

/-!
# Left ray topology on $\omega_1$ (S000217)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000217** — Left ray topology on `ω₁`: the open sets are the downward-closed sets
(the Alexandrov topology for the reverse order). -/
@[pibase topology S000217]
abbrev LeftRayOmega1 := Topology.WithLowerSet OrdinalOmega1

end PiBase
