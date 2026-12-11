module

public import Mathlib

/-!
# Irregular lattice topology (S000071)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000071** — Irregular lattice topology on `ℕ²`: with `A = {(i,k) : i > 0}` and
`B = {(i,0)}`, every point of `A` is open, the point `(i,0)` (`i > 0`) has the local basis
`U_n(i) = {(i,k) : k = 0 or k ≥ n}`, and `(0,0)` has the local basis
`V_n = {(i,k) : i = k = 0 or i, k ≥ n}`. -/
@[pibase topology S000071]
structure IrregularLattice where
  /-- a point of `ℕ²` -/
  val : ℕ × ℕ

instance : TopologicalSpace IrregularLattice :=
  generateFrom
    ({S | ∃ p : ℕ × ℕ, 0 < p.1 ∧ S = {x : IrregularLattice | x.val = p}} ∪
      {S | ∃ i n : ℕ, 0 < i ∧
        S = {x : IrregularLattice | x.val.1 = i ∧ (x.val.2 = 0 ∨ n ≤ x.val.2)}} ∪
      {S | ∃ n : ℕ, S = {x : IrregularLattice |
        (x.val.1 = 0 ∧ x.val.2 = 0) ∨ (n ≤ x.val.1 ∧ n ≤ x.val.2)}})

end PiBase
