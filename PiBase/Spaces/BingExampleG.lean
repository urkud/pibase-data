module

public import Mathlib
public import PiBase.Spaces.Common.bingPoint

/-!
# Bing's Example G (S000136)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- **S000136** — Bing's Example G: `X = 2^(2^ℝ)` (modeled by `Set ℝ → Bool`) where the
points of `M = {x_r : r ∈ ℝ}` have their usual product neighborhoods and all points of
`X ∖ M` are isolated. -/
@[pibase topology S000136]
abbrev BingExampleG := WithTopology (Set ℝ → Bool) <|
  generateFrom
    ({S | ∃ V : Set (Set ℝ → Bool), IsOpen V ∧ S = {x : (Set ℝ → Bool) | x ∈ V}} ∪
      {S | ∃ f : Set ℝ → Bool, (¬ ∃ r : ℝ, f = bingPoint r) ∧ S = {x : (Set ℝ → Bool) | x = f}})

end PiBase
