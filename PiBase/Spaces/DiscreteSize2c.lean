module

public import Mathlib

/-!
# Discrete space of size $2^{\mathfrak c}$ (S000219)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000219** — Discrete space of size `2^𝔠` (modeled by `Set ℝ` with the discrete
topology). -/
@[pibase topology S000219]
structure DiscreteSize2c where
  /-- a subset of `ℝ` (a point of a set of cardinality `2^𝔠`) -/
  val : Set ℝ

instance : TopologicalSpace DiscreteSize2c := ⊥

end PiBase
