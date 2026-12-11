module

public import Mathlib

/-!
# Double origin plane (S000066)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000066** — Double origin plane: `ℝ²` together with a second origin `0*`
(modeled by `(ℝ × ℝ) ⊕ Unit`, where `inr ()` is `0*`). Points other than the two origins
have their usual punctured-plane neighborhoods; the two origins have the upper/lower
half-disc neighborhoods. -/
@[pibase topology S000066]
structure DoubleOriginPlane where
  /-- a point of `(ℝ × ℝ) ⊕ Unit` -/
  val : (ℝ × ℝ) ⊕ Unit

instance : TopologicalSpace DoubleOriginPlane :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (0, 0) ∉ V ∧
        S = {x : DoubleOriginPlane | ∃ p ∈ V, x.val = Sum.inl p}} ∪
      {S | ∃ n : ℕ, 0 < n ∧
        S = {x : DoubleOriginPlane | x.val = Sum.inl (0, 0) ∨
          ∃ p : ℝ × ℝ, x.val = Sum.inl p ∧ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ 0 < p.2}} ∪
      {S | ∃ n : ℕ, 0 < n ∧
        S = {x : DoubleOriginPlane | x.val = Sum.inr () ∨
          ∃ p : ℝ × ℝ, x.val = Sum.inl p ∧ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ p.2 < 0}})

end PiBase
