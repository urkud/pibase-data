module

public import Mathlib

/-!
# Left ray topology on $\omega$ (S000199)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000199** — Left ray topology on `ω`: the Alexandrov (lower-set) topology on `ℕ`. -/
@[pibase topology S000199]
abbrev LeftRayNat := Topology.WithLowerSet ℕ

end PiBase
