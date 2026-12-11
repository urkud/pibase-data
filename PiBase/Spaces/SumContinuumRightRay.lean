module

public import Mathlib
public import PiBase.Spaces.RightRayReal

/-!
# Sum of continuum-many Right Ray Topology on the Reals (S000082)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000082** — Topological sum of continuum-many copies of the right ray topology on `ℝ`
(S000042). -/
@[pibase topology S000082]
abbrev SumContinuumRightRay := Σ _ : ℝ, RightRayReal

end PiBase
