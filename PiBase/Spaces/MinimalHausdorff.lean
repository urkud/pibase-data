module

public import Mathlib

/-!
# Minimal Hausdorff topology (S000098)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The linearly ordered set `A = {1, 2, 3, …, ω, …, -3, -2, -1}`, i.e. `ω + 1 + ω*`, with
its order topology. -/
abbrev MHOrder := Lex (WithTop ℕ ⊕ ℕᵒᵈ)

instance : TopologicalSpace MHOrder := Preorder.topology MHOrder

/-- **S000098** — Minimal Hausdorff topology: `X = A × ω ∪ {a, -a}` (modeled by
`(A × ω) ⊕ {a, -a}`), where `A = ω + 1 + ω*` and the ideal points `a`, `-a` have the
neighborhoods `M_n^+(a) = {a} ∪ {(i,j) : i < ω, j > n}` and
`M_n^-(-a) = {-a} ∪ {(i,j) : i > ω, j > n}`. -/
@[pibase topology S000098]
abbrev MinimalHausdorff := WithTopology ((MHOrder × ℕ) ⊕ Bool) <|
  generateFrom
    ({S | ∃ V : Set (MHOrder × ℕ), IsOpen V ∧
        S = {x : ((MHOrder × ℕ) ⊕ Bool) | ∃ p ∈ V, x = Sum.inl p}} ∪
      {S | ∃ n : ℕ, S = {x : ((MHOrder × ℕ) ⊕ Bool) | x = Sum.inr false ∨
        ∃ (i : MHOrder) (j : ℕ), (∃ k : ℕ, i = toLex (Sum.inl (k : WithTop ℕ))) ∧ n < j ∧
          x = Sum.inl (i, j)}} ∪
      {S | ∃ n : ℕ, S = {x : ((MHOrder × ℕ) ⊕ Bool) | x = Sum.inr true ∨
        ∃ (i : MHOrder) (j : ℕ), (∃ m : ℕ, i = toLex (Sum.inr (OrderDual.toDual m))) ∧ n < j ∧
          x = Sum.inl (i, j)}})

end PiBase
