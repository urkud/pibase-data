module

public import Mathlib
public import PiBase.Spaces.DiscreteReal

/-!
# Baire space of weight continuum $B(\mathfrak c)$ (S000102)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000102** — Baire space of weight continuum `B(𝔠) = ℝ^ω` with `ℝ` discrete
(S000003): the countable product of copies of the discrete real line. -/
@[pibase topology S000102]
abbrev BaireSpaceContinuum := ℕ → DiscreteReal

end PiBase
