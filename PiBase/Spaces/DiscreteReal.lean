module

public import Mathlib

/-!
# Discrete topology on $\mathbb R$ (S000003)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000003** — Discrete topology on `ℝ`. -/
@[pibase topology S000003]
structure DiscreteReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace DiscreteReal := ⊥

end PiBase
