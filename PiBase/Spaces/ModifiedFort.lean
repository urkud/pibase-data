module

public import Mathlib

/-!
# Modified Fort space on $\mathbb R$ (S000024)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000024** — Modified Fort space on `ℝ ∪ {∞₁, ∞₂}`: points of `ℝ` are isolated and
neighborhoods of each `∞ᵢ` are the cofinite subsets containing that point. Here the two
ideal points are modeled by `Bool`. -/
@[pibase topology S000024]
structure ModifiedFort where
  /-- a point of `ℝ ⊕ Bool` (`Bool` indexing the two ideal points) -/
  val : ℝ ⊕ Bool

instance : TopologicalSpace ModifiedFort :=
  generateFrom
    ({S | ∃ r : ℝ, S = {x : ModifiedFort | x.val = Sum.inl r}} ∪
      {S | ∃ b : Bool, (∃ x ∈ S, x.val = Sum.inr b) ∧ Sᶜ.Finite})

end PiBase
