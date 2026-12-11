module

public import Mathlib

/-!
# `bingPoint`

An auxiliary construction shared by several spaces.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- The point `x_r ∈ 2^(2^ℝ)` associated to `r ∈ ℝ`: `x_r(λ) = 1 ⟺ r ∈ λ`. -/
noncomputable def bingPoint (r : ℝ) : Set ℝ → Bool := fun lam => if r ∈ lam then true else false

end PiBase
