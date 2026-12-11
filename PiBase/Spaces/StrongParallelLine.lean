module

public import Mathlib

/-!
# Strong parallel line topology (S000094)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000094** — Strong parallel line topology on `A ∪ B`, where `A = {(x,0) : 0 < x ≤ 1}`
and `B = {(x,1) : 0 ≤ x < 1}` (modeled by `(0,1] ⊕ [0,1)`, `inl = A`, `inr = B`).
The basis consists of the sets `V = {(x,1) : a ≤ x < b}` and
`U = {(x,0) : a < x ≤ b} ∪ {(x,1) : a < x < b}`. -/
@[pibase topology S000094]
structure StrongParallelLine where
  /-- a point of `A ⊕ B` -/
  val : {x : ℝ // 0 < x ∧ x ≤ 1} ⊕ {x : ℝ // 0 ≤ x ∧ x < 1}

instance : TopologicalSpace StrongParallelLine :=
  generateFrom
    ({S | ∃ a b : ℝ, S = {p : StrongParallelLine |
        ∃ s : {x : ℝ // 0 ≤ x ∧ x < 1}, a ≤ s.val ∧ s.val < b ∧ p.val = Sum.inr s}} ∪
      {S | ∃ a b : ℝ, S = {p : StrongParallelLine |
        (∃ s : {x : ℝ // 0 < x ∧ x ≤ 1}, a < s.val ∧ s.val ≤ b ∧ p.val = Sum.inl s) ∨
        (∃ s : {x : ℝ // 0 ≤ x ∧ x < 1}, a < s.val ∧ s.val < b ∧ p.val = Sum.inr s)}})

end PiBase
