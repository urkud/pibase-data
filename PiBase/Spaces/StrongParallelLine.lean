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
abbrev StrongParallelLine := WithTopology ({x : ℝ // 0 < x ∧ x ≤ 1} ⊕ {x : ℝ // 0 ≤ x ∧ x < 1}) <|
  generateFrom
    ({S | ∃ a b : ℝ, S = {p : ({x : ℝ // 0 < x ∧ x ≤ 1} ⊕ {x : ℝ // 0 ≤ x ∧ x < 1}) |
        ∃ s : {x : ℝ // 0 ≤ x ∧ x < 1}, a ≤ s.val ∧ s.val < b ∧ p = Sum.inr s}} ∪
      {S | ∃ a b : ℝ, S = {p : ({x : ℝ // 0 < x ∧ x ≤ 1} ⊕ {x : ℝ // 0 ≤ x ∧ x < 1}) |
        (∃ s : {x : ℝ // 0 < x ∧ x ≤ 1}, a < s.val ∧ s.val ≤ b ∧ p = Sum.inl s) ∨
        (∃ s : {x : ℝ // 0 ≤ x ∧ x < 1}, a < s.val ∧ s.val < b ∧ p = Sum.inr s)}})

end PiBase
