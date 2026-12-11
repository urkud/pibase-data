module

public import Mathlib

/-!
# Line with uncountably many origins (S000085)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000085** — Line with uncountably many origins: `ℝ ∖ {0}` together with one origin
`0_α` for each `α` in a set of size `2^𝔠` (modeled by `{r : ℝ // r ≠ 0} ⊕ Set ℝ`). -/
@[pibase topology S000085]
abbrev LineUncountablyManyOrigins := WithTopology ({r : ℝ // r ≠ 0} ⊕ Set ℝ) <|
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧
        S = {x : ({r : ℝ // r ≠ 0} ⊕ Set ℝ) | ∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x = Sum.inl s}} ∪
      {S | ∃ (V : Set ℝ) (α : Set ℝ), IsOpen V ∧ (0 : ℝ) ∈ V ∧
        S = {x : ({r : ℝ // r ≠ 0} ⊕ Set ℝ) |
          (∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x = Sum.inl s) ∨ x = Sum.inr α}})

end PiBase
