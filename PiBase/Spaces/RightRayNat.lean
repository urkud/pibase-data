module

public import Mathlib

/-!
# Right ray topology on $\omega$ (S000200)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000200** — Right ray topology on `ω`: the Alexandrov (upper-set) topology on `ℕ`. -/
@[pibase topology S000200]
abbrev RightRayNat := Topology.WithUpperSet ℕ

end PiBase
