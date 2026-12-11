module

public import Mathlib

/-!
# Closed upper half-plane $\mathbb R^2_+$ (S000225)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000225** — Closed upper half-plane `{(x,y) : y ≥ 0}` with the subspace topology. -/
@[pibase topology S000225]
abbrev ClosedUpperHalfPlane := {p : ℝ × ℝ // 0 ≤ p.2}

end PiBase
