module

public import Mathlib

/-!
# Disjoint union of continuum many copies of $\mathbb{Q}$ (S000182)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000182** — Disjoint union of continuum-many copies of `ℚ` (S000027). -/
@[pibase topology S000182]
abbrev DisjointUnionContinuumRationals := Σ _ : ℝ, ℚ

end PiBase
