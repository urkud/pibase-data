module

public import Mathlib

/-!
# Simplified arens square (S000073)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- The underlying set of `SimplifiedArensSquare`. -/
abbrev SimplifiedArensSquare.Carrier := {x : ℝ × ℝ //
  (0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1) ∨ x = (0, 0) ∨ x = (1, 0)}

/-- **S000073** — Simplified Arens square: `S = (0,1)²` together with `(0,0)` and `(1,0)`,
where `S` has its Euclidean subspace topology and the two extra points have the local bases
`U_n(0,0) = {(0,0)} ∪ {(x,y) : x < 1/2, y < 1/n}` and
`U_n(1,0) = {(1,0)} ∪ {(x,y) : 1/2 < x, y < 1/n}`. -/
@[pibase topology S000073]
abbrev SimplifiedArensSquare := WithTopology SimplifiedArensSquare.Carrier <|
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧
        S = {p : SimplifiedArensSquare.Carrier |
          (0 < p.val.1 ∧ p.val.1 < 1 ∧ 0 < p.val.2 ∧ p.val.2 < 1) ∧ p.val ∈ V}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {p : SimplifiedArensSquare.Carrier | p.val = (0, 0) ∨
        (0 < p.val.1 ∧ p.val.1 < 1 / 2 ∧ 0 < p.val.2 ∧ p.val.2 < 1 / (n : ℝ))}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {p : SimplifiedArensSquare.Carrier | p.val = (1, 0) ∨
        (1 / 2 < p.val.1 ∧ p.val.1 < 1 ∧ 0 < p.val.2 ∧ p.val.2 < 1 / (n : ℝ))}})

end PiBase
