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
structure LineTwoOrigins where
  /-- a point of `ℝ ⊕ {0₂}` -/
  val : ℝ ⊕ Unit

instance : TopologicalSpace LineTwoOrigins :=
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧ S = {x : LineTwoOrigins | ∃ r ∈ V, x.val = Sum.inl r}} ∪
      {S | ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
        S = {x : LineTwoOrigins | (∃ r ∈ V, r ≠ 0 ∧ x.val = Sum.inl r) ∨ x.val = Sum.inr ()}})

end PiBase
