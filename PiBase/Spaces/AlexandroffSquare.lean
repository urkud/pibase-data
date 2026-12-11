module

public import Mathlib

/-!
# Alexandroff square (S000099)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- The underlying set of `AlexandroffSquare`. -/
abbrev AlexandroffSquare.Carrier := {x : ℝ × ℝ //
  (0 ≤ x.1 ∧ x.1 ≤ 1) ∧ (0 ≤ x.2 ∧ x.2 ≤ 1)}

/-- **S000099** — Alexandroff square: the unit square `[0,1]²` where an off-diagonal point
`(x,y)` (`x ≠ y`) has the vertical-segment neighborhoods `{x} × (y-ε, y+ε)`, and a diagonal
point `(x,x)` has neighborhoods `S × (x-ε, x+ε)` with `S` a cofinite subset of `[0,1]`
containing `x`. -/
@[pibase topology S000099]
abbrev AlexandroffSquare := WithTopology AlexandroffSquare.Carrier <|
  generateFrom
    ({S | ∃ (a b ε : ℝ), a ≠ b ∧ 0 < ε ∧
        S = {p : AlexandroffSquare.Carrier | p.val.1 = a ∧ b - ε < p.val.2 ∧ p.val.2 < b + ε}} ∪
      {S | ∃ (x ε : ℝ) (C : Set ℝ), 0 < ε ∧ x ∈ C ∧ Cᶜ.Finite ∧
        S = {p : AlexandroffSquare.Carrier | p.val.1 ∈ C ∧ x - ε < p.val.2 ∧ p.val.2 < x + ε}})

end PiBase
