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
structure ModifiedTelophase where
  /-- a point of `[0, ∞) ⊕ {∞_E, ∞_D}` -/
  val : {x : ℝ // 0 ≤ x} ⊕ Bool

instance : TopologicalSpace ModifiedTelophase :=
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧
        S = {x : ModifiedTelophase | ∃ s : {r : ℝ // 0 ≤ r}, s.val ∈ V ∧ x.val = Sum.inl s}} ∪
      {S | ∃ a : ℝ, S = {x : ModifiedTelophase | x.val = Sum.inr false ∨
        ∃ s : {r : ℝ // 0 ≤ r}, a < s.val ∧ (¬ ∃ k : ℕ, s.val = 2 * k) ∧ x.val = Sum.inl s}} ∪
      {S | ∃ a : ℝ, S = {x : ModifiedTelophase | x.val = Sum.inr true ∨
        ∃ s : {r : ℝ // 0 ≤ r}, a < s.val ∧ (¬ ∃ k : ℕ, s.val = 2 * k + 1) ∧ x.val = Sum.inl s}})

end PiBase
