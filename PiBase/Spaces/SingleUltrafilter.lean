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
structure SingleUltrafilter (F : Ultrafilter ℕ) where
  /-- a point of `Option ℕ` (`none` is the ultrafilter `F`) -/
  val : Option ℕ

instance (F : Ultrafilter ℕ) : TopologicalSpace (SingleUltrafilter F) :=
  generateFrom
    ({S | ∃ n : ℕ, S = {x : SingleUltrafilter F | x.val = some n}} ∪
      {S | ∃ A : Set ℕ, A ∈ F ∧
        S = {x : SingleUltrafilter F | (∃ a ∈ A, x.val = some a) ∨ x.val = none}})

end PiBase
