module

public import Mathlib

/-!
# Euclidean Plane $\mathbb R^2$ (S000176)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000176** — Euclidean plane `ℝ²` with the product topology. -/
@[pibase topology S000176]
abbrev EuclideanPlane := ℝ × ℝ

end PiBase
