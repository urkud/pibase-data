module

public import Mathlib

/-!
# Sphere $S^2$ (S000169)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000169** — Sphere `S²`: the unit sphere in `ℝ³` with the subspace topology. -/
@[pibase topology S000169]
abbrev Sphere2 := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

end PiBase
