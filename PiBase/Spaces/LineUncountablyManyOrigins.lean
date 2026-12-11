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
structure LineUncountablyManyOrigins where
  /-- a point of `(ℝ ∖ {0}) ⊕ S`, with `|S| = 2^𝔠` -/
  val : {r : ℝ // r ≠ 0} ⊕ Set ℝ

instance : TopologicalSpace LineUncountablyManyOrigins :=
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧
        S = {x : LineUncountablyManyOrigins | ∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x.val = Sum.inl s}} ∪
      {S | ∃ (V : Set ℝ) (α : Set ℝ), IsOpen V ∧ (0 : ℝ) ∈ V ∧
        S = {x : LineUncountablyManyOrigins |
          (∃ s : {r : ℝ // r ≠ 0}, s.val ∈ V ∧ x.val = Sum.inl s) ∨ x.val = Sum.inr α}})

end PiBase
