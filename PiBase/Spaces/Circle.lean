module

public import Mathlib

/-!
# Circle $S^1$ (S000170)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000170** — Circle `S¹`: the unit circle in `ℝ²` with the subspace topology. -/
@[pibase topology S000170]
abbrev Circle := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

end PiBase
