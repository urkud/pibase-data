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
abbrev ModifiedFort := WithTopology (ℝ ⊕ Bool) <|
  generateFrom
    ({S | ∃ r : ℝ, S = {x : (ℝ ⊕ Bool) | x = Sum.inl r}} ∪
      {S | ∃ b : Bool, (∃ x ∈ S, x = Sum.inr b) ∧ Sᶜ.Finite})

end PiBase
