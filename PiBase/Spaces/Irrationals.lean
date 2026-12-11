module

public import Mathlib

/-!
# Irrational numbers $\mathbb R\setminus\mathbb Q$ (S000028)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000028** — Irrational numbers `ℝ ∖ ℚ` with the subspace topology from `ℝ`. -/
@[pibase topology S000028]
abbrev Irrationals : Type := {x : ℝ // Irrational x}

end PiBase
