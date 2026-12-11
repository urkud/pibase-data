module

public import Mathlib

/-!
# Simplified arens square (S000073)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- **S000073** — Simplified Arens square: `S = (0,1)²` together with `(0,0)` and `(1,0)`,
where `S` has its Euclidean subspace topology and the two extra points have the local bases
`U_n(0,0) = {(0,0)} ∪ {(x,y) : x < 1/2, y < 1/n}` and
`U_n(1,0) = {(1,0)} ∪ {(x,y) : 1/2 < x, y < 1/n}`. -/
@[pibase topology S000073]
structure SimplifiedArensSquare where
  /-- a point of `S ∪ {(0,0), (1,0)}` -/
  val : ℝ × ℝ
  /-- proof the point lies in the carrier set -/
  mem : (0 < val.1 ∧ val.1 < 1 ∧ 0 < val.2 ∧ val.2 < 1) ∨ val = (0, 0) ∨ val = (1, 0)

instance : TopologicalSpace SimplifiedArensSquare :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧
        S = {p : SimplifiedArensSquare |
          (0 < p.val.1 ∧ p.val.1 < 1 ∧ 0 < p.val.2 ∧ p.val.2 < 1) ∧ p.val ∈ V}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {p : SimplifiedArensSquare | p.val = (0, 0) ∨
        (0 < p.val.1 ∧ p.val.1 < 1 / 2 ∧ 0 < p.val.2 ∧ p.val.2 < 1 / (n : ℝ))}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {p : SimplifiedArensSquare | p.val = (1, 0) ∨
        (1 / 2 < p.val.1 ∧ p.val.1 < 1 ∧ 0 < p.val.2 ∧ p.val.2 < 1 / (n : ℝ))}})

end PiBase
