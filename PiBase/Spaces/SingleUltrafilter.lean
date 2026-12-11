module

public import Mathlib

/-!
# Single ultrafilter subspace of $\beta\omega$ (S000111)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Filter

/-- **S000111** — Single ultrafilter subspace of `βω`: for a fixed non-principal
ultrafilter `F`, the space `ω ∪ {F}` (modeled by `Option ℕ`, with `none = F`) with the
points of `ω` isolated and neighborhoods of `F` the sets `U ∪ {F}` for `U ∈ F`. -/
@[pibase topology S000111]
abbrev SingleUltrafilter (F : Ultrafilter ℕ) := WithTopology (Option ℕ) <|
  generateFrom
    ({S | ∃ n : ℕ, S = {x : (Option ℕ) | x = some n}} ∪
      {S | ∃ A : Set ℕ, A ∈ F ∧
        S = {x : (Option ℕ) | (∃ a ∈ A, x = some a) ∨ x = none}})

end PiBase
