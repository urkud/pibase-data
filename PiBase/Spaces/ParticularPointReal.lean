module

public import Mathlib
public import PiBase.Constructors

/-!
# Particular point topology on $\mathbb R$ (S000009)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000009** — Particular point topology on `ℝ` (`p = 0`). -/
@[pibase topology S000009]
abbrev ParticularPointReal := WithTopology ℝ (particularPointTopology (0 : ℝ))

end PiBase
