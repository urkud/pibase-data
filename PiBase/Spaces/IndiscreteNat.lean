module

public import Mathlib

/-!
# Indiscrete topology on $\omega$ (S000193)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000193** — Indiscrete topology on `ω`. -/
@[pibase topology S000193]
structure IndiscreteNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace IndiscreteNat := ⊤

end PiBase
