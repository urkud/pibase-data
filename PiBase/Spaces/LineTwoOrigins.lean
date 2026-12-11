module

public import Mathlib

/-!
# Line with two origins (S000083)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000083** — Line with two origins: `ℝ` with the origin `0` replaced by two points
`0₁, 0₂` (modeled by `ℝ ⊕ Unit`, with `inl 0 = 0₁` and `inr () = 0₂`). -/
@[pibase topology S000083]
abbrev LineTwoOrigins := WithTopology (ℝ ⊕ Unit) <|
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧ S = {x : (ℝ ⊕ Unit) | ∃ r ∈ V, x = Sum.inl r}} ∪
      {S | ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
        S = {x : (ℝ ⊕ Unit) | (∃ r ∈ V, r ≠ 0 ∧ x = Sum.inl r) ∨ x = Sum.inr ()}})

end PiBase
