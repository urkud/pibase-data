module

public import Mathlib

/-!
# Modified telophase topology (S000192)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000192** — Modified telophase topology: `[0, ∞) ∪ {∞_E, ∞_D}` (modeled by
`{x : ℝ // 0 ≤ x} ⊕ Bool`, `inr false = ∞_E`, `inr true = ∞_D`), where points of `[0, ∞)`
have their usual neighborhoods, `∞_E` has basic neighborhoods `(a, ∞) ∖ E` (`E` the even
naturals) and `∞_D` has basic neighborhoods `(a, ∞) ∖ D` (`D` the odd naturals). -/
@[pibase topology S000192]
abbrev ModifiedTelophase := WithTopology ({x : ℝ // 0 ≤ x} ⊕ Bool) <|
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧
        S = {x : ({x : ℝ // 0 ≤ x} ⊕ Bool) | ∃ s : {r : ℝ // 0 ≤ r}, s.val ∈ V ∧ x = Sum.inl s}} ∪
      {S | ∃ a : ℝ, S = {x : ({x : ℝ // 0 ≤ x} ⊕ Bool) | x = Sum.inr false ∨
        ∃ s : {r : ℝ // 0 ≤ r}, a < s.val ∧ (¬ ∃ k : ℕ, s.val = 2 * k) ∧ x = Sum.inl s}} ∪
      {S | ∃ a : ℝ, S = {x : ({x : ℝ // 0 ≤ x} ⊕ Bool) | x = Sum.inr true ∨
        ∃ s : {r : ℝ // 0 ≤ r}, a < s.val ∧ (¬ ∃ k : ℕ, s.val = 2 * k + 1) ∧ x = Sum.inl s}})

end PiBase
