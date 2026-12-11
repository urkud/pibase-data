module

public import Mathlib

/-!
# Continuum power of a countable discrete space (S000101)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000101** — Continuum power of a countable discrete space: `ω^𝔠`, the product of
continuum-many copies of discrete `ℕ`. -/
@[pibase topology S000101]
abbrev ContinuumPowerDiscreteNat := ℝ → ℕ

end PiBase
