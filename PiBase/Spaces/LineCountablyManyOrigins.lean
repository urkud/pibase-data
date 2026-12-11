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
structure LineCountablyManyOrigins where
  /-- a point of `(ℝ ∖ {0}) ⊕ ω` -/
  val : {r : ℝ // r ≠ 0} ⊕ ℕ

instance : TopologicalSpace LineCountablyManyOrigins :=
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧
        S = {x : LineCountablyManyOrigins | ∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x.val = Sum.inl s}} ∪
      {S | ∃ (V : Set ℝ) (α : ℕ), IsOpen V ∧ (0 : ℝ) ∈ V ∧
        S = {x : LineCountablyManyOrigins |
          (∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x.val = Sum.inl s) ∨ x.val = Sum.inr α}})

end PiBase
