module

public import Mathlib
public import PiBase.Spaces.FortissimoAleph1

/-!
# Dieudonné plank (S000191)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000191** — Dieudonné plank: the product of S000155 (the cocountable space on
`[0, ω₁]`, here modeled by `FortissimoAleph1`) and S000020 (the convergent sequence
`ω + 1 = OnePoint ℕ`). -/
@[pibase topology S000191]
abbrev DieudonnePlank := FortissimoAleph1 × OnePoint ℕ

end PiBase
