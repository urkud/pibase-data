module

public import Mathlib
public import PiBase.Spaces.TychonoffPlank

/-!
# Deleted Tychonoff plank (S000079)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000079** — Deleted Tychonoff plank: the Tychonoff plank with the corner point
`(ω₁, ω)` removed, with the subspace topology. -/
@[pibase topology S000079]
abbrev DeletedTychonoffPlank :=
  {p : TychonoffPlank // ¬ (p.1.val = ω₁ ∧ p.2 = OnePoint.infty)}

end PiBase
