module

public import Mathlib
public import PiBase.Spaces.OnePointSequentialFan

/-!
# Converging sequence of non-Hausdorff spaces (S000186)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- **S000186** — Converging sequence of non-Hausdorff spaces: for `Y` the one-point
compactification of the sequential fan (S000097), the space `X = (Y × ω) ∪ {∞}` (modeled by
`Option (Y × ℕ)`, `none = ∞`), where `Y × ω` is open with the product topology and the basic
neighborhoods of `∞` are `(Y × {m ≥ n}) ∪ {∞}`. -/
@[pibase topology S000186]
structure ConvergingNonHausdorff where
  /-- a point of `(Y × ω) ⊕ {∞}`, with `Y =` S000097 -/
  val : Option (OnePointSequentialFan × ℕ)

instance : TopologicalSpace ConvergingNonHausdorff :=
  generateFrom
    ({S | ∃ V : Set (OnePointSequentialFan × ℕ), IsOpen V ∧
        S = {x : ConvergingNonHausdorff | ∃ p ∈ V, x.val = some p}} ∪
      {S | ∃ n : ℕ, S = {x : ConvergingNonHausdorff | x.val = none ∨
        ∃ (y : OnePointSequentialFan) (m : ℕ), n ≤ m ∧ x.val = some (y, m)}})

end PiBase
