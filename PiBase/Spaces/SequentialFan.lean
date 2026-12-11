module

public import Mathlib

/-!
# Sequential fan with $\omega$-many spines (S000131)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000131** — Sequential fan `S_ω` with `ω`-many spines: `(ω × ω) ∪ {∞}` (modeled by
`Option (ℕ × ℕ)`, with `none = ∞`), the points of `ω × ω` isolated and the neighborhoods of
`∞` the sets `U_f = {∞} ∪ {(m,n) : n ≥ f(m)}` for `f : ω → ω`. -/
@[pibase topology S000131]
structure SequentialFan where
  /-- a point of `Option (ℕ × ℕ)` (`none` is the limit point `∞`) -/
  val : Option (ℕ × ℕ)

instance : TopologicalSpace SequentialFan :=
  generateFrom
    ({S | ∃ p : ℕ × ℕ, S = {x : SequentialFan | x.val = some p}} ∪
      {S | ∃ f : ℕ → ℕ,
        S = {x : SequentialFan | x.val = none ∨ ∃ m n : ℕ, x.val = some (m, n) ∧ f m ≤ n}})

end PiBase
