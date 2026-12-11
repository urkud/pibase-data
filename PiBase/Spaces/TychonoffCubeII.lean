module

public import Mathlib

/-!
# Continuum power of $[0,1]$ (S000103)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000103** — Tychonoff cube `I^I` (of weight `𝔠`): the space of functions
`[0,1] → [0,1]` with the product (pointwise convergence) topology. -/
@[pibase topology S000103]
abbrev TychonoffCubeII := unitInterval → unitInterval

end PiBase
