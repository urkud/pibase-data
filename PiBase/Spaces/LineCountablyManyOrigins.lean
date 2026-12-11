module

public import Mathlib

/-!
# Line with countably many origins (S000084)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000084** — Line with countably many origins: `ℝ ∖ {0}` together with one origin `0_α`
for each `α ∈ ω` (modeled by `{r : ℝ // r ≠ 0} ⊕ ℕ`). -/
@[pibase topology S000084]
abbrev LineCountablyManyOrigins := WithTopology ({r : ℝ // r ≠ 0} ⊕ ℕ) <|
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧
        S = {x : ({r : ℝ // r ≠ 0} ⊕ ℕ) | ∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x = Sum.inl s}} ∪
      {S | ∃ (V : Set ℝ) (α : ℕ), IsOpen V ∧ (0 : ℝ) ∈ V ∧
        S = {x : ({r : ℝ // r ≠ 0} ⊕ ℕ) |
          (∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x = Sum.inl s) ∨ x = Sum.inr α}})

end PiBase
