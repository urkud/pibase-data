module

public import Mathlib
public import PiBase.Constructors

/-!
# pi-base spaces: Batch 12

The poset `{-1, 0_a, 0_b} ∪ {1/n}` with its Alexandrov topology, and the irregular lattice
topology.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000152** — The poset `{-1, 0_a, 0_b} ∪ {1/n}_{n≥1}` (modeled by `Option (Bool ⊕ ℕ)`,
with `none = -1`, `inl false = 0_a`, `inl true = 0_b`, `inr k = 1/(k+1)`) with the Alexandrov
topology: `-1` is below everything, `0_a` and `0_b` are incomparable and below every `1/n`,
and the `1/n` have their usual order. The open sets are the upper sets. -/
@[pibase topology S000152]
structure PosetMinusOne where
  /-- a point of `{-1, 0_a, 0_b} ∪ {1/n}` -/
  val : Option (Bool ⊕ ℕ)

instance : TopologicalSpace PosetMinusOne :=
  generateFrom
    ({{x : PosetMinusOne | x.val = some (Sum.inl false) ∨ ∃ k : ℕ, x.val = some (Sum.inr k)}} ∪
      {{x : PosetMinusOne | x.val = some (Sum.inl true) ∨ ∃ k : ℕ, x.val = some (Sum.inr k)}} ∪
      {S | ∃ n : ℕ, S = {x : PosetMinusOne | ∃ m : ℕ, m ≤ n ∧ x.val = some (Sum.inr m)}})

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
