module

public import Mathlib

/-!
# Rational numbers $\mathbb Q$ (S000027)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000027** — Rational numbers `ℚ` with the subspace topology from `ℝ`. -/
@[pibase topology S000027]
abbrev RationalNumbers : Type := ℚ

end PiBase
