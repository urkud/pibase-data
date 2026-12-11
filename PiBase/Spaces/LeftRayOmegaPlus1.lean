module

public import Mathlib

/-!
# Left ray topology on $\omega+1$ (S000166)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000166** — Left ray topology on `ω + 1`: the Alexandrov (lower-set) topology for the
reverse ordering on `ω + 1 = WithTop ℕ`. -/
@[pibase topology S000166]
abbrev LeftRayOmegaPlus1 := Topology.WithLowerSet (WithTop ℕ)

end PiBase
