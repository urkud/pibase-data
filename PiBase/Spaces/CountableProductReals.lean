module

public import Mathlib

/-!
# Countable product of reals $\mathbb R^\omega$ (S000030)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000030** — Countable product of reals `ℝ^ω` with the product topology. -/
@[pibase topology S000030]
abbrev CountableProductReals : Type := ℕ → ℝ

end PiBase
