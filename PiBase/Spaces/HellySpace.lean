module

public import Mathlib

/-!
# Helly space (S000105)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000105** — Helly space: the subspace of the Tychonoff cube `I^I` (S000103)
consisting of the non-decreasing functions. -/
@[pibase topology S000105]
abbrev HellySpace := {f : unitInterval → unitInterval // Monotone f}

end PiBase
