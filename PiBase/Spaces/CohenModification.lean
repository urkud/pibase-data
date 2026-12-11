module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# Cohen's modification of $\omega_1\times(\omega_1+1)$ (S000207)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000207** — Cohen's modification of `ω₁ × (ω₁+1)`: the product `ω₁ × (ω₁+1)` modified
by declaring the points of `ω₁ × ω₁` isolated; the point `⟨α, ω₁⟩` with `α > 0` has the local
base `(β, α] × (γ, ω₁]`, and `⟨0, ω₁⟩` has the local base `{0} × (γ, ω₁]`. -/
@[pibase topology S000207]
structure CohenModification where
  /-- a point of `ω₁ × (ω₁ + 1)` -/
  val : OrdinalOmega1 × OrdinalOmega1Plus1

instance : TopologicalSpace CohenModification :=
  generateFrom
    ({S | ∃ (a : OrdinalOmega1) (b : OrdinalOmega1Plus1), b.val < ω₁ ∧
        S = {x : CohenModification | x.val = (a, b)}} ∪
      {S | ∃ (α : OrdinalOmega1) (β γ : Ordinal.{0}), 0 < α.val ∧
        S = {x : CohenModification | β < x.val.1.val ∧ x.val.1.val ≤ α.val ∧
          γ < x.val.2.val ∧ x.val.2.val ≤ ω₁}} ∪
      {S | ∃ γ : Ordinal.{0}, S = {x : CohenModification | x.val.1.val = 0 ∧
        γ < x.val.2.val ∧ x.val.2.val ≤ ω₁}})

end PiBase
