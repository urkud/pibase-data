module

public import Mathlib

/-!
# Hilbert cube $[0,1]^\omega$ (S000032)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000032** — Hilbert cube `[0,1]^ω` with the product topology. -/
@[pibase topology S000032]
abbrev HilbertCube : Type := ℕ → unitInterval

end PiBase
