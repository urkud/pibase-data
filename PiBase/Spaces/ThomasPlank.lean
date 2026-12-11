module

public import Mathlib
public import PiBase.Spaces.FortReals

/-!
# Thomas plank (S000091)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000091** — Thomas plank: homeomorphic to `(Y₁ × Y₂) ∖ {(∞, ∞)}` where `Y₁` is the
Fort space on the reals (S000154) and `Y₂` is the convergent sequence `ω + 1` (S000020). -/
@[pibase topology S000091]
abbrev ThomasPlank :=
  {p : FortReals × OnePoint ℕ // ¬ (p.1 = OnePoint.infty ∧ p.2 = OnePoint.infty)}

end PiBase
