module

public import Mathlib

/-!
# Alexandroff square (S000099)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- **S000099** — Alexandroff square: the unit square `[0,1]²` where an off-diagonal point
`(x,y)` (`x ≠ y`) has the vertical-segment neighborhoods `{x} × (y-ε, y+ε)`, and a diagonal
point `(x,x)` has neighborhoods `S × (x-ε, x+ε)` with `S` a cofinite subset of `[0,1]`
containing `x`. -/
@[pibase topology S000099]
structure AlexandroffSquare where
  /-- a point of `[0,1]²` -/
  val : ℝ × ℝ
  /-- proof the point lies in `[0,1]²` -/
  mem : (0 ≤ val.1 ∧ val.1 ≤ 1) ∧ (0 ≤ val.2 ∧ val.2 ≤ 1)

instance : TopologicalSpace AlexandroffSquare :=
  generateFrom
    ({S | ∃ (a b ε : ℝ), a ≠ b ∧ 0 < ε ∧
        S = {p : AlexandroffSquare | p.val.1 = a ∧ b - ε < p.val.2 ∧ p.val.2 < b + ε}} ∪
      {S | ∃ (x ε : ℝ) (C : Set ℝ), 0 < ε ∧ x ∈ C ∧ Cᶜ.Finite ∧
        S = {p : AlexandroffSquare | p.val.1 ∈ C ∧ x - ε < p.val.2 ∧ p.val.2 < x + ε}})

end PiBase
