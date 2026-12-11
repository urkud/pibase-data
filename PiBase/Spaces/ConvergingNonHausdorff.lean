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
abbrev ConvergingNonHausdorff := WithTopology (Option (OnePointSequentialFan × ℕ)) <|
  generateFrom
    ({S | ∃ V : Set (OnePointSequentialFan × ℕ), IsOpen V ∧
        S = {x : (Option (OnePointSequentialFan × ℕ)) | ∃ p ∈ V, x = some p}} ∪
      {S | ∃ n : ℕ, S = {x : (Option (OnePointSequentialFan × ℕ)) | x = none ∨
        ∃ (y : OnePointSequentialFan) (m : ℕ), n ≤ m ∧ x = some (y, m)}})

end PiBase
