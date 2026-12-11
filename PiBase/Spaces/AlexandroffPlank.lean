module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# Alexandroff plank (S000081)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000081** — Alexandroff plank: `[0, ω₁] × [-1, 1]` with its product topology together
with the additional open sets `U(α, n) = {(ω₁, 0)} ∪ (α, ω₁] × (0, 1/n)`. -/
@[pibase topology S000081]
structure AlexandroffPlank where
  /-- a point of `[0, ω₁] × [-1, 1]` -/
  val : OrdinalOmega1Plus1 × {y : ℝ // -1 ≤ y ∧ y ≤ 1}

instance : TopologicalSpace AlexandroffPlank :=
  generateFrom
    ({S | ∃ (A : Set OrdinalOmega1Plus1) (B : Set {y : ℝ // -1 ≤ y ∧ y ≤ 1}),
        IsOpen A ∧ IsOpen B ∧ S = {p : AlexandroffPlank | p.val.1 ∈ A ∧ p.val.2 ∈ B}} ∪
      {S | ∃ (α : Ordinal.{0}) (n : ℕ), 0 < n ∧
        S = {p : AlexandroffPlank | (p.val.1.val = ω₁ ∧ p.val.2.val = 0) ∨
          (α < p.val.1.val ∧ 0 < p.val.2.val ∧ p.val.2.val < 1 / (n : ℝ))}})

end PiBase
