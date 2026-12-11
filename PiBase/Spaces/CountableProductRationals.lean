module

public import Mathlib

/-!
# Countable product of rationals $\mathbb Q^\omega$ (S000146)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000146** — Countable product of rationals `ℚ^ω` with the product topology. -/
@[pibase topology S000146]
abbrev CountableProductRationals := ℕ → ℚ

end PiBase
