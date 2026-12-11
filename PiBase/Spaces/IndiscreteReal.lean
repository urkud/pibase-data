module

public import Mathlib

/-!
# Indiscrete topology on $\mathbb R$ (S000194)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000194** — Indiscrete topology on `ℝ`. -/
@[pibase topology S000194]
abbrev IndiscreteReal := WithTopology ℝ ⊤

end PiBase
