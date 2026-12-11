module

public import Mathlib

/-!
# Euclidean real numbers $\mathbb R$ (S000025)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000025** — Euclidean real numbers `ℝ` with the standard topology. -/
@[pibase topology S000025]
abbrev EuclideanReal : Type := ℝ

end PiBase
